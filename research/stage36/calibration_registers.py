"""Online scalar-register implementation of the existing Stage31 decoder.

The scalar API exposes ring operations/comparisons, but no integer coercion,
floor, modulus, hashing, or bit inspection. All actual bit output is charged.
Python exact objects are reference semantics, not a unit-time Python claim.
"""

from collections import Counter
from dataclasses import replace
from fractions import Fraction as Q
from itertools import product
from math import lcm
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage24.calibration import Certificate
from research.stage25.calibration import limbs
from research.stage26.basis import check_chart, exact_labels, pow2, scaled_basis
from research.stage30.calibration import Dyadic, Unreduced, dot, dyadic_log
from research.stage31.decoder import LayeredDecoder, LayeredMotherChart, Restart, signed_digits


class Register:
    """Opaque exact scalar; division denotes constant-many pair ring operations."""

    __slots__ = ("_value", "cost")
    __hash__ = None

    def __init__(self, value, cost):
        self._value, self.cost = value, cost

    def _binary(self, other, operation):
        assert isinstance(other, Register) and other.cost is self.cost
        self.cost["scalar_operations"] += 1
        return Register(operation(self._value, other._value), self.cost)

    def __add__(self, other):
        return self._binary(other, lambda a, b: a+b)

    def __sub__(self, other):
        return self._binary(other, lambda a, b: a-b)

    def __mul__(self, other):
        return self._binary(other, lambda a, b: a*b)

    def __truediv__(self, other):
        return self._binary(other, lambda a, b: a/b)

    def __lt__(self, other):
        self.cost["scalar_comparisons"] += 1
        return self._value < other._value

    def __le__(self, other):
        self.cost["scalar_comparisons"] += 1
        return self._value <= other._value

    def __eq__(self, other):
        if not isinstance(other, Register):
            raise TypeError("register comparison needs a scalar register")
        self.cost["scalar_comparisons"] += 1
        return self._value == other._value

    def __int__(self):
        raise TypeError("use comparison-based explicit export")

    def __floordiv__(self, other):
        raise TypeError("no scalar floor oracle")

    def __mod__(self, other):
        raise TypeError("no scalar modulus oracle")

    def bit_length(self):
        raise TypeError("use a proved explicit bound")

    @property
    def numerator(self):
        raise TypeError("no scalar representation inspection")

    @property
    def denominator(self):
        raise TypeError("no scalar representation inspection")


class OnlineRegisters:
    def __init__(self):
        self.cost = Counter()
        self.zero, self.one, self.two = (Register(i, self.cost) for i in (0, 1, 2))
        self.powers = [self.one]

    def fixed(self, value):
        """Offline transfer of a previously explicit integer into a scalar cell."""
        assert isinstance(value, int)
        self.cost["offline_setup_bits"] += max(1, abs(value).bit_length())+1
        return Register(value, self.cost)

    def ingest(self, value):
        """Construct a scalar from actual bits already present online."""
        word = bin(abs(value))[2:]
        result = self.zero
        for bit in word:
            result = result*self.two
            if bit == "1":
                result = result+self.one
        self.cost["online_ingested_bits"] += len(word)+1
        return self.zero-result if value < 0 else result

    def export(self, value, width):
        """Read a bounded signed integer only by comparisons and subtraction."""
        while len(self.powers) <= width:
            self.powers.append(self.powers[-1]*self.two)
        negative = value < self.zero
        remainder = self.zero-value if negative else value
        if not remainder < self.powers[width]:
            raise AssertionError("proved integer export bound was violated")
        word = []
        for p in reversed(self.powers[:width]):
            if p <= remainder:
                word.append("1")
                remainder = remainder-p
            else:
                word.append("0")
        assert remainder == self.zero
        self.cost["exported_bits"] += width+1
        result = int("".join(word), 2) if word else 0
        return -result if negative else result

    def power(self, base, exponent, unit):
        """Repeated squaring with an already explicit signed exponent."""
        if exponent < 0:
            base = unit/base
        word = bin(abs(exponent))[2:]
        result = unit
        for bit in word:
            result = result*result
            if bit == "1":
                result = result*base
        self.cost["explicit_power_bits"] += len(word)+1
        return result

    def bounded_log(self, value, base, unit, multiplier, cap):
        """The original closed-range real log reader, without scalar bit access."""
        assert base > unit and multiplier > 0
        if value == unit:
            return 0
        negative = value < unit
        magnitude = unit/value if negative else value
        magnitude = self.power(magnitude, multiplier, unit)
        p, powers = base, []
        # cap is an explicit, precomputed bound; its bit length is not a scalar oracle.
        width = cap.bit_length()
        while len(powers) < width and p <= magnitude:
            powers.append(p)
            p = p*p
        if p <= magnitude:
            return None
        word = []
        for p in reversed(powers):
            if p <= magnitude:
                word.append("1")
                magnitude = magnitude/p
            else:
                word.append("0")
        self.cost["log_read_bits"] += len(word)+1
        answer = int("".join(word), 2) if word else 0
        if answer > cap or (answer == cap and magnitude > unit):
            return None
        return -answer-int(magnitude != unit) if negative else answer

    def inner(self, left, right):
        total = self.zero
        for a, b in zip(left, right, strict=True):
            total = total+a*b
        return total

    def positive_modulus(self, value, modulus):
        """Exact integer residue using only scalar doubling/comparison/subtraction."""
        negative = value < self.zero
        remainder = self.zero-value if negative else value
        powers, p = [], modulus
        while p <= remainder:
            powers.append(p)
            p = p*self.two
        for p in reversed(powers):
            if p <= remainder:
                remainder = remainder-p
        self.cost["modulus_control_steps"] += len(powers)
        if negative and remainder != self.zero:
            remainder = modulus-remainder
        return remainder


class RegisterDecoder(OnlineRegisters):
    """One request at a time: no operation receives any future mother request."""

    def __init__(self, prior, weights):
        super().__init__()
        self.prior = prior
        self.raw_unit, self.raw_base = (Register(v, self.cost) for v in (prior.unit, prior.base))
        self.coupling = [tuple(self.fixed(a) for a in row) for row in prior.coupling]
        self.scales = [Register(layer.scale, self.cost) for layer in prior.layers]
        self.layer_powers = [tuple(Register(v, self.cost) for v in layer.powers)
                             for layer in prior.layers]
        self.field_widths = [
            (layer.quotient_cap+(prior.block_base-1)*sum(map(abs, row))+prior.grid).bit_length()+2
            for layer, row in zip(prior.layers, prior.coupling, strict=True)]
        self.reps = prior.representatives+tuple(prior.terminal_basis)
        self.rep_rows = [tuple(self.fixed(int(a)) for a in row) for row in zip(*self.reps)]
        self.terminal_powers = tuple(Register(v, self.cost) for v in prior.terminal_powers)
        self.modular = prior.terminal_projection
        if self.modular is not None:
            p = self.modular
            self.reciprocals = [tuple(self.fixed(a) for a in row) for row in p.reciprocals]
            self.mod_basis = [tuple(self.fixed(a) for a in row) for row in p.basis]
            b = p.base
            self.base_scalar, self.square_scalar = self.fixed(b), self.fixed(b*b)
            self.half_square = self.fixed(b*b//2)
            self.modulus_scalar = self.fixed(p.engine.modulus)
            diagonal_bound = p.count*(b-1)**2
            self.round_width = (diagonal_bound*(1+b+b*b)+b*b//2).bit_length()+2
            self.lift_width = (len(p.signs)*(b-1)**2).bit_length()+2
        denominator = lcm(*(a.denominator for a in weights)) if weights else 1
        numerators = [int(denominator*a) for a in weights]
        self.weight_numerators = tuple(self.fixed(a) for a in numerators)
        self.weight_denominator = denominator
        self.denominator_scalar, self.q_scalar = self.fixed(denominator), self.fixed(prior.q)
        bound = (prior.q*prior.representative_cap*sum(map(abs, numerators))
                 +denominator*prior.residual_cap+1)
        self.proxy_width = bound.bit_length()+1

    def modular_candidate(self, target):
        p = self.modular
        assert p is not None
        # Even this wide remainder is obtained without a floor/modulus primitive.
        residue_reg = self.positive_modulus(self.ingest(target), self.modulus_scalar)
        residue = self.export(residue_reg, p.engine.modulus.bit_length())
        fields = limbs(residue, p.width, p.count)
        input_regs = tuple(self.ingest(a) for a in fields)
        rounded = []
        for sign, row in zip(p.signs, self.reciprocals, strict=True):
            diagonals = []
            for k in range(p.depth-2, p.depth+1):
                total = self.zero
                for j, a in enumerate(row):
                    if 0 <= k-j < p.count:
                        total = total+a*input_regs[k-j]
                diagonals.append(total)
            low, middle, high = diagonals
            combined = low+self.base_scalar*middle+self.square_scalar*high
            if sign < 0:
                combined = self.zero-combined
            emitted = self.export(combined+self.half_square, self.round_width)
            # Division/modulus are bit shifts/masks on an actual short bit string.
            rounded.append(self.ingest((emitted//(p.base*p.base)) % p.base))
        short = []
        for row in self.mod_basis:
            emitted = self.export(self.inner(row, rounded), self.lift_width)
            short.append((emitted+p.base//2) % p.base-p.base//2)
        if any(abs(a) > p.engine.bound for a in short):
            return None
        self.cost["terminal_candidates"] += 1
        return tuple(short[:-1]), short[-1]

    def query(self, value):
        d = self.prior
        self.cost["queries"] += 1
        remainder = Register(value, self.cost)
        fields = []
        for i, layer in enumerate(d.layers):
            target = self.raw_unit/remainder if layer.multiplier < 0 else remainder
            scaled = (self.bounded_log(target, self.scales[i], self.raw_unit,
                                      abs(layer.multiplier), layer.quotient_cap)
                      if layer.multiplier else 0)
            if scaled is None:
                self.cost["rejections"] += 1
                return None
            corrected = self.ingest(scaled)-self.inner(self.coupling[i], fields)
            explicit = self.export(corrected, self.field_widths[i])
            coordinate = (explicit+d.grid//2)//d.grid
            if (abs(coordinate) > layer.coordinate_cap
                    or 3*abs(explicit-d.grid*coordinate) > d.grid):
                self.cost["rejections"] += 1
                return None
            digits = signed_digits(coordinate, d.block_bits, len(layer.representatives))
            for digit, power in zip(digits, self.layer_powers[i], strict=True):
                fields.append(self.ingest(digit))
                if digit:
                    remainder = remainder/self.power(power, digit, self.raw_unit)
            self.cost["decoded_layers"] += 1

        if self.modular is not None:
            target = self.bounded_log(remainder, self.raw_base, self.raw_unit,
                                      d.terminal_grid//d.q, d.terminal_cap)
            candidate = self.modular_candidate(target) if target is not None else None
            if candidate is None:
                self.cost["rejections"] += 1
                return None
            for coefficient, power in zip(candidate[0], self.terminal_powers, strict=True):
                fields.append(self.ingest(coefficient))
                if coefficient:
                    remainder = remainder/self.power(power, coefficient, self.raw_unit)

        residual = self.bounded_log(remainder, self.raw_base, self.raw_unit, 1, d.residual_cap)
        if residual is None:
            self.cost["rejections"] += 1
            return None
        coefficient_regs = ([self.inner(row, fields) for row in self.rep_rows]
                            if self.reps else [self.zero]*d.size)
        coefficients = tuple(self.export(c, d.representative_cap.bit_length()+1)
                             for c in coefficient_regs)
        assert max(map(abs, coefficients), default=0) <= d.representative_cap
        numerator = (self.q_scalar*self.inner(self.weight_numerators, coefficient_regs)
                     +self.denominator_scalar*self.ingest(residual))
        explicit_numerator = self.export(numerator, self.proxy_width)
        # Keep the shared denominator; no online gcd/fraction-reduction oracle.
        proxy = (explicit_numerator, d.q*self.weight_denominator)
        self.cost["accepted"] += 1
        return Certificate(coefficients, Q(residual, d.q)), proxy


class ColdRegisterChart(LayeredMotherChart):
    """Dyadic fixture integration; every actual triangle uses current row maxima.

The Dyadic backend represents enormous powers exactly in tests. In the
algorithm those target powers are computed from the actual mother minor by
the original bounded repeated-squaring routine; their logarithms are not read.
"""

    def rebuild(self):
        super().rebuild()
        self.register_decoder = (RegisterDecoder(self.decoder, self.weights)
                                 if self.decoder is not None else None)

    def triangle(self, price, trial_basis=None):
        self.stored_triangle = None
        self.spec = replace(self.spec, gap_budget=0)
        return super().triangle(price, None)

    def batch(self, rows):
        keys = dict.fromkeys([self.reference_key, *(k for row in rows for k, _ in row.values())])
        for key in keys:
            if key in self.decoded:
                continue
            # Test backend's encoding of the genuine positive scalar |minor|^q.
            target_log = dyadic_log(abs(self.raw[key]))
            value = Dyadic(self.q*target_log)
            self.counters["attempted_mothers"] += 1
            if self.register_decoder is None:
                reader = OnlineRegisters()
                result = reader.bounded_log(Register(value, reader.cost),
                    Register(Dyadic(1), reader.cost), Register(Dyadic(0), reader.cost),
                    1, self.q*(len(self.learned)*self.test_height+3))
                answer = Q(result, self.q) if result is not None else None
            else:
                result = self.register_decoder.query(value)
                # Fraction is only the existing test chart's reference interface.
                answer = Q(*result[1]) if result is not None else None
            if answer is None:
                # Independent test audit of the genuine learning guard.
                old = tuple(dyadic_log(abs(self.raw[k])) for k in self.learned)
                assert all(abs(target_log-dot(s, old)) > 2
                           for s in product((-1, 0, 1), repeat=len(old)))
                self.learned.append(key)
                self.counters["restarts"] += 1
                self.rebuild()
                self.stored_triangle = None
                raise Restart
            assert answer == target_log
            self.decoded[key] = answer
            self.counters["committed_mothers"] += 1


def check_opaque_interface():
    engine = OnlineRegisters()
    x = Register(123, engine.cost)
    blocked = 0
    for operation in (lambda: int(x), lambda: x//x, lambda: x % x,
                      lambda: x.bit_length(), lambda: x.numerator,
                      lambda: x.denominator, lambda: hash(x)):
        try:
            operation()
        except TypeError:
            blocked += 1
        else:
            raise AssertionError("opaque operation unexpectedly allowed")
    for value in range(-65, 66):
        assert engine.export(Register(value, engine.cost), 8) == value
        assert engine.ingest(value)._value == value  # reference audit, outside the algorithm
        residue = engine.positive_modulus(Register(value, engine.cost), engine.fixed(7))
        assert engine.export(residue, 3) == value % 7
    return {"forbidden_operations_blocked": blocked, "integer_exports_checked": 131,
            "comparison_modulus_checks": 131,
            "operation_counts": dict(engine.cost)}


def check_decoders():
    fixtures = ((), (10,), (130,),
                (1 << 600, (1 << 601)+(1 << 350), 1 << 180),
                ((1 << 250)+30, (1 << 251)+75))
    q, totals = 8, Counter()
    cases = []
    for logs in fixtures:
        prior = LayeredDecoder(tuple(Dyadic(q*a) for a in logs), q, Dyadic(0), Dyadic(1))
        weights = tuple(Q((1 << (64+17*i))+i, 1 << 20) for i in range(len(logs)))
        engine = RegisterDecoder(prior, weights)
        for s in product((-1, 0, 1), repeat=len(logs)):
            for residual in (-2, 0, 2):
                target = dot(s, logs)+residual
                raw = Dyadic(q*target)
                old = prior.certificates((raw,))[0]
                new = engine.query(raw)
                assert old is not None and new is not None and new[0] == old
                assert dot(new[0].coefficients, logs)+new[0].residual == target
                assert Q(*new[1]) == dot(new[0].coefficients, weights)+new[0].residual
                totals["witness_requests"] += 1
        previous = 0
        for step in range(12):
            s = tuple((previous+step+i) % 3-1 for i in range(len(logs)))
            raw = Dyadic(q*(dot(s, logs)+step % 3-1))
            result = engine.query(raw)
            assert result is not None
            previous = sum(result[0].coefficients)
            totals["adaptive_requests"] += 1
        # Requests outside the witness promise are compared, not automatically accepted.
        for target in (sum(map(abs, logs))+17, -sum(map(abs, logs))-31):
            raw = Dyadic(q*target)
            old, new = prior.certificates((raw,))[0], engine.query(raw)
            assert (old is None) == (new is None)
            if old is not None:
                assert new[0] == old
            totals["unpromised_requests"] += 1
        cases.append({"dimension": len(logs), "layers": len(prior.layers),
                      "fields": len(prior.representatives),
                      "terminal_rank": len(prior.terminal_basis),
                      "operation_counts": dict(engine.cost)})
    assert any(case["layers"] > 1 for case in cases)
    assert any(case["terminal_rank"] > 0 for case in cases)
    assert sum(case["operation_counts"].get("rejections", 0) for case in cases) > 0
    return {"counts": dict(totals), "cases": cases}


def check_scalar_input_conventions():
    records = []
    for sign in (-1, 1):
        high = (pow2(1100)*Q(3, 4))**sign
        for name, wrap in (("reduced_rational", lambda x: x),
                           ("unreduced_pair", lambda x: Unreduced(x.numerator*3, x.denominator*3))):
            q = 2
            prior = LayeredDecoder((wrap(high**q),), q, wrap(Q(1)), wrap(Q(2)), test_grid=64)
            engine = RegisterDecoder(prior, (Q(7, 3),))
            for ratio in (Q(9, 7), Q(7, 9), Q(2), Q(1, 2), Q(8), Q(1, 8), Q(16), Q(1, 16)):
                raw = wrap((high*ratio)**q)
                old, new = prior.certificates((raw,))[0], engine.query(raw)
                assert (old is None) == (new is None)
                if old is not None:
                    assert new[0] == old and Q(*new[1]) == Q(7, 3)*old.coefficients[0]+old.residual
            records.append({"convention": name, "log_sign": sign,
                            "targets": 8, "operation_counts": dict(engine.cost)})
    return records


def check_cold_triangles():
    matrix = ((Q(1), Q(0), pow2(-1200), Q(0)),
              (Q(0), Q(1), Q(0), -pow2(-1800)))
    chart = ColdRegisterChart(matrix, (0, 1))
    prices = ((0, 0, 0, 0), (0, 0, -1200, -1800),
              (2, 0, -1203, -1800), (0, 3, -1200, -1804))
    traces = []
    for price in prices:
        while True:
            try:
                reply = chart.reply(price)
            except Restart:
                continue
            break
        scales = [pow2(-p) for p in price]
        check_chart(chart, reply, scales)
        exact = scaled_basis(chart.rows, scales, reply[2])
        assert exact_labels(reply[0], reply[2], chart.eps) == exact_labels(exact, reply[2], chart.eps)
        rows, pivots = chart.stored_triangle
        assert all(chart.scores(row, price)[pivot] == max(chart.scores(row, price).values())
                   for row, pivot in zip(rows, pivots, strict=True))
        assert chart.spec.gap_budget == 0
        traces.append({"price": price, "triangle_pivots": pivots,
                       "terminal_basis": reply[2], "exchanges": reply[-1]})
    assert len({tuple(t["triangle_pivots"]) for t in traces}) > 1
    return {"rank": 2, "coordinates": 4, "traces": traces, "counters": dict(chart.counters)}


def check_payer_integration():
    """Use the new online decoder and fresh triangle inside both actual payers.

    This preserves the Stage29 label implementation. Stage36's combined
    coverage-label integration is checked separately in labels.py.
    """
    from unittest.mock import patch
    from research.stage29 import pay

    with patch.object(pay, "ModularMotherChart", ColdRegisterChart):
        results = [pay.real_tree(side) for side in (-1, 1)]
    assert [entry["certificate"] for entry in results] == ["infeasible", "feasible"]
    assert all(entry["actual_quotes"] > 0 and entry["slot_cuts"] > 0 for entry in results)
    return results


def checks():
    return {"opaque_interface": check_opaque_interface(),
            "decoder": check_decoders(),
            "scalar_input_conventions": check_scalar_input_conventions(),
            "cold_triangles": check_cold_triangles(),
            "payer_integration": check_payer_integration(),
            "scope": ("Exact reference and allowed-operation checks for the online scalar decoder "
                      "and fresh-maximal triangle. Preprocessing and the asymptotic bit/height "
                      "bounds use the written proof; this is not a Python complexity benchmark "
                      "or the whole LP solver. The stronger all-short-integer-bit implementation "
                      "retains the Stage31 decoder bound.") }


if __name__ == "__main__":
    report = checks()
    encoded = json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True)+"\n"
    Path(__file__).with_suffix(".json").write_text(encoded)
    print(encoded, end="")
