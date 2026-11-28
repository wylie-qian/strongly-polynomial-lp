"""Exact small-instance checks for calibration with one removed direction per layer."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
from random import Random
import json
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage17.check_compress import close_in_span, lll, nearest, one, residual, sign_round
from research.stage17.real_trace import Restart, pow2
from research.stage24.calibration import Certificate
from research.stage25.calibration import rectangular_product
from research.stage26.basis import ShadowChart, check_chart, exact_labels, scaled_basis
from research.stage27.decoder import ModularProjection
from research.stage28.decoder import BatchProjection
from research.stage30.calibration import (
    Dyadic, Unreduced, dot, dyadic_log, monomial, power_of_two_ceiling,
)


def bounded_log(value, base, unit, multiplier, cap):
    """Read the signed floor in a closed interval using a single bit buffer."""
    assert base > unit and multiplier > 0 and cap >= 0
    if value == unit:
        return 0
    negative = value < unit
    magnitude = unit/value if negative else value
    if magnitude == base:
        return (-multiplier if negative else multiplier) if multiplier <= cap else None
    magnitude = magnitude**multiplier
    power = base
    powers = []
    width = cap.bit_length()
    while len(powers) < width and power <= magnitude:
        powers.append(power)
        power *= power
    if power <= magnitude:
        return None
    bits = bytearray(b'0'*len(powers))
    for i, power in enumerate(reversed(powers)):
        if power <= magnitude:
            bits[i] = ord('1')
            magnitude /= power
    answer = int(bits, 2) if bits else 0
    if answer > cap or (answer == cap and magnitude > unit):
        return None
    return -answer-int(magnitude != unit) if negative else answer


def inverse_length_guard(squared_length):
    """Find the smallest power of two above one and the reciprocal length."""
    if squared_length >= 1:
        return 1
    numerator, denominator = squared_length.numerator, squared_length.denominator
    exponent = max(0, (denominator.bit_length()-numerator.bit_length())//2)
    while squared_length*(1 << (2*exponent)) < 1:
        exponent += 1
    return 1 << exponent


def signed_digits(value, width, count):
    bits = f'{abs(value):0{width*count}b}'
    assert len(bits) == width*count
    sign = -1 if value < 0 else 1
    return tuple(sign*int(bits[end-width:end], 2) for end in range(len(bits), 0, -width))


def digit_representatives(last, prefix, base, count):
    reps = []
    for j in range(count):
        target = tuple(base**j*a for a in last)
        within_prefix = close_in_span(target, prefix)
        reps.append(tuple(a-b for a, b in zip(target, within_prefix, strict=True)))
    return tuple(reps)


@dataclass(frozen=True)
class Layer:
    prefix: tuple
    last: tuple
    ordinary_perpendicular: tuple
    graph_dual: tuple
    low_gain: int
    gain: int
    scale: object
    multiplier: int
    quotient_cap: int
    coordinate_cap: int
    representatives: tuple
    powers: tuple


class LayeredDecoder:
    """Reduce each signed coordinate's digits modulo the next coefficient lattice."""

    def __init__(self, sources, q, unit, base, *, test_block_bits=None, test_grid=None):
        self.sources = tuple(sources)
        self.q, self.unit, self.base = q, unit, base
        m = self.size = len(sources)
        self.cutoff = 4*(m+1)
        self.envelope = 1 << (16*(m+1))
        self.block_bits = test_block_bits or (self.envelope.bit_length()+7)//8*8
        self.block_base = 1 << self.block_bits
        self.witness_cap = self.envelope*self.block_base*(m+1)**8
        self.inverse_bound = (1 << (2*m+4))*(m+1)**2
        self.relative_cap = self.inverse_bound*(1+self.witness_cap)+1
        max_coordinate = (m+self.witness_cap+1)*2*self.envelope**m
        self.field_cap = m*((max_coordinate.bit_length()+self.block_bits-1)//self.block_bits)
        assert self.envelope*self.block_base*self.field_cap+m <= self.witness_cap
        self.grid = test_grid or power_of_two_ceiling(256*(self.relative_cap
                                                        +self.block_base*self.field_cap+1))
        self.layers = []
        self.gain_checks = 0
        self.build_chain()
        self.offsets = [0]
        for layer in self.layers:
            self.offsets.append(self.offsets[-1]+len(layer.representatives))
        assert self.offsets[-1] <= self.field_cap
        self.representatives = tuple(v for layer in self.layers for v in layer.representatives)
        self.coupling = [tuple(nearest(self.grid*dot(layer.graph_dual[:-1], v))
                               for v in self.representatives[:self.offsets[i]])
                         for i, layer in enumerate(self.layers)]
        self.representative_cap = (self.block_base*self.field_cap*self.rep_envelope
                                   +len(self.terminal_basis)*self.envelope*self.terminal_bound)

    @property
    def rep_envelope(self):
        return self.envelope+2*(self.envelope+1)*(self.size+self.witness_cap+1)

    def graph_trial(self, basis, fixed_digits, fixed_grid, gain):
        self.gain_checks += 1
        graph = [tuple(fixed_grid*a for a in row)+(gain*digit,)
                 for row, digit in zip(basis, fixed_digits, strict=True)]
        lift, stars = lll(graph)
        assert all(a % fixed_grid == 0 for row in lift for a in row[:-1])
        projected = tuple(tuple(a//fixed_grid for a in row[:-1]) for row in lift)
        last_star = tuple(a/fixed_grid for a in stars[-1])
        return projected, last_star, dot(last_star, last_star)

    def install_layer(self, basis, graph_star, low_gain, gain, scale):
        prefix, last = basis[:-1], basis[-1]
        _, prefix_stars = lll(prefix)
        perpendicular = residual(last, prefix_stars)
        squared = dot(perpendicular, perpendicular)
        inverse = inverse_length_guard(squared)
        dual = tuple(a/dot(graph_star, graph_star) for a in graph_star)
        alpha = gain*dual[-1]
        assert alpha**2*squared <= self.envelope**2
        multiplier = nearest(self.grid*alpha)
        quotient_cap = (self.grid*self.envelope*inverse+1)*self.relative_cap
        previous_bound = self.witness_cap if self.layers else 0
        coordinate_cap = (self.size+previous_bound+1)*inverse
        count = (coordinate_cap.bit_length()+self.block_bits-1)//self.block_bits
        reps = digit_representatives(last, prefix, self.block_base, count)
        for j, rep in enumerate(reps):
            normal = residual(rep, prefix_stars)
            assert normal == tuple(self.block_base**j*a for a in perpendicular)
            inner = tuple(a-b for a, b in zip(rep, normal, strict=True))
            assert dot(inner, inner) <= self.envelope**2
            assert dot(rep, rep) <= self.rep_envelope**2
        powers = tuple(monomial(self.sources, row, self.unit) for row in reps)
        self.layers.append(Layer(prefix, last, perpendicular, dual, low_gain, gain, scale,
                                 multiplier, quotient_cap, coordinate_cap, reps, powers))

    def build_chain(self):
        basis = tuple(one(i, self.size) for i in range(self.size))
        stop_gain = 0
        while basis:
            reduced, stars = lll(basis)
            basis = tuple(reduced)
            while basis and dot(stars[-1], stars[-1]) > self.cutoff**2:
                self.install_layer(basis, (*stars[-1], F(0)), 0, 0, self.unit)
                basis, stars = basis[:-1], stars[:-1]
            if not basis:
                break

            values = tuple(monomial(self.sources, row, self.unit) for row in basis)
            scale = max(max(z, self.unit/z) for z in values)
            stop_gain = 1
            if bounded_log(scale, self.base, self.unit, 1, 128*self.q) is not None:
                break
            rank = len(basis)
            max_column = max(sum(map(abs, row)) for row in basis)
            high_gain = power_of_two_ceiling(2*self.cutoff**rank*max_column
                                             * (1 << ((rank*(rank-1)+3)//4)))
            fixed_grid = power_of_two_ceiling(128*high_gain*self.relative_cap)
            digits = tuple(bounded_log(z, scale, self.unit, fixed_grid, fixed_grid)
                           for z in values)
            assert all(a is not None for a in digits) and max(map(abs, digits)) == fixed_grid
            trial = self.graph_trial(basis, digits, fixed_grid, 1)
            if trial[2] > self.cutoff**2:
                low_gain, gain = 0, 1
            else:
                low, high = 0, high_gain.bit_length()-1
                trial = self.graph_trial(basis, digits, fixed_grid, high_gain)
                assert trial[2] > self.cutoff**2
                while high-low > 1:
                    middle = (low+high)//2
                    tested = self.graph_trial(basis, digits, fixed_grid, 1 << middle)
                    if tested[2] > self.cutoff**2:
                        high, trial = middle, tested
                    else:
                        low = middle
                low_gain, gain = 1 << low, 1 << high
            stop_gain = gain
            if bounded_log(scale, self.base, self.unit, 1, 128*self.q*gain) is not None:
                break
            projected, graph_star, _ = trial
            assert all(dot(row, row) <= self.envelope**2 for row in projected)
            self.install_layer(projected, graph_star, low_gain, gain, scale)
            basis = projected[:-1]

        self.terminal_basis = basis
        self.terminal_bound = 0
        self.terminal_powers = ()
        self.terminal_projection = None
        self.residual_cap = 3*self.q
        if basis:
            self.terminal_grid = self.q*power_of_two_ceiling(self.relative_cap)
            multiplier = self.terminal_grid//self.q
            self.terminal_powers = tuple(monomial(self.sources, row, self.unit) for row in basis)
            self.terminal_cap = self.terminal_grid*(3+128*stop_gain*self.relative_cap)
            weights = tuple(bounded_log(z, self.base, self.unit, multiplier, self.terminal_cap)
                            for z in self.terminal_powers)
            assert all(w is not None for w in weights)
            engine = ModularProjection(weights, self.terminal_grid)
            self.terminal_projection = BatchProjection(engine)
            self.terminal_bound = engine.bound
            self.residual_cap = self.q*((len(basis)+1)*engine.bound+1)
            self.residual_cap = (self.residual_cap+self.terminal_grid-1)//self.terminal_grid

    def certificates(self, values, audit=None, witnesses=None):
        if not values:
            return []
        width = len(values)
        fields = [[0]*width for _ in self.representatives]
        adjustments = [[0]*width for _ in self.layers]
        remainder = list(values)
        active = [True]*width
        witness_reps = [(0,)*self.size for _ in values] if witnesses is not None else None

        def solve(lo, hi):
            if lo == hi:
                return
            if hi-lo == 1:
                layer = self.layers[lo]
                start, end = self.offsets[lo:lo+2]
                for j in range(width):
                    if not active[j]:
                        continue
                    target, multiplier = remainder[j], layer.multiplier
                    if multiplier < 0:
                        target = self.unit/target
                    scaled = (bounded_log(target, layer.scale, self.unit, abs(multiplier),
                                          layer.quotient_cap) if multiplier else 0)
                    if scaled is None:
                        active[j] = False
                        continue
                    field = scaled-adjustments[lo][j]
                    coordinate = (field+self.grid//2)//self.grid
                    if abs(coordinate) > layer.coordinate_cap or 3*abs(field-self.grid*coordinate) > self.grid:
                        active[j] = False
                        continue
                    digits = signed_digits(coordinate, self.block_bits, end-start)
                    for row, power, digit in zip(fields[start:end], layer.powers, digits, strict=True):
                        row[j] = digit
                        if digit:
                            remainder[j] /= power**digit
                    if audit is not None:
                        audit['rounded_coordinates'] += 1
                        audit['nonleading_nonzero_fields'] += sum(bool(d) for d in digits[1:])
                        audit['negative_effective_slopes'] += multiplier < 0
                    if witnesses is not None:
                        target_coordinate = tuple(a-b for a, b in zip(
                            witnesses[j], witness_reps[j], strict=True))
                        normal = layer.ordinary_perpendicular
                        assert dot(target_coordinate, normal) == coordinate*dot(normal, normal)
                        witness_reps[j] = tuple(old+dot(digits, row) for old, row in zip(
                            witness_reps[j], zip(*layer.representatives), strict=True))
                        assert dot(witness_reps[j], witness_reps[j]) <= self.witness_cap**2
                        assert remainder[j] == values[j]/monomial(self.sources, witness_reps[j], self.unit)
                return
            middle = (lo+hi)//2
            solve(lo, middle)
            start, end = self.offsets[lo], self.offsets[middle]
            update = rectangular_product([row[start:end] for row in self.coupling[middle:hi]],
                                         fields[start:end])
            for old, new in zip(adjustments[middle:hi], update, strict=True):
                for j in range(width):
                    old[j] += new[j]
            solve(middle, hi)

        solve(0, len(self.layers))
        reps = list(self.representatives)
        if self.terminal_projection is not None:
            selected, targets = [], []
            for j in range(width):
                if not active[j]:
                    continue
                target = bounded_log(remainder[j], self.base, self.unit,
                                     self.terminal_grid//self.q, self.terminal_cap)
                if target is None:
                    active[j] = False
                else:
                    selected.append(j)
                    targets.append(target)
            terminal_fields = [[0]*width for _ in self.terminal_basis]
            for j, candidate in zip(selected, self.terminal_projection.candidates(targets), strict=True):
                if candidate is None:
                    active[j] = False
                    continue
                coefficients, _ = candidate
                for row, p, a in zip(terminal_fields, self.terminal_powers, coefficients, strict=True):
                    row[j] = a
                    if a:
                        remainder[j] /= p**a
                if audit is not None:
                    audit['terminal_mod_candidates'] += 1
            reps.extend(self.terminal_basis)
            fields.extend(terminal_fields)

        coefficient_rows = (rectangular_product(tuple(zip(*reps)), fields)
                            if reps else [[0]*width for _ in range(self.size)])
        answers = []
        for j in range(width):
            final = (bounded_log(remainder[j], self.base, self.unit, 1, self.residual_cap)
                     if active[j] else None)
            if final is None:
                answers.append(None)
                continue
            c = tuple(row[j] for row in coefficient_rows)
            assert max(map(abs, c), default=0) <= self.representative_cap
            assert remainder[j] == values[j]/monomial(self.sources, c, self.unit)
            answers.append(Certificate(c, F(final, self.q)))
        return answers


class LayeredMotherChart(ShadowChart):
    """Small dyadic integration with the ordinary triangular mother interface."""

    def __init__(self, rows, basis, test_height=128):
        super().__init__(rows, basis)
        self.test_height = test_height
        self.rebuild()

    def rebuild(self):
        logs = tuple(dyadic_log(abs(self.raw[key])) for key in self.learned)
        self.decoder = None
        self.weights = tuple(map(F, logs))
        if max(map(abs, logs), default=0) >= self.test_height:
            self.decoder = LayeredDecoder(tuple(Dyadic(self.q*a) for a in logs),
                                          self.q, Dyadic(0), Dyadic(1))
            self.counters['coefficient_layers'] += len(self.decoder.layers)
            self.counters['terminal_short_moduli'] += self.decoder.terminal_projection is not None
            radius = self.q*self.type_budget*(1+len(logs)*self.decoder.representative_cap
                                              +self.decoder.residual_cap)
            shortened = sign_round((*logs, 1), radius)
            self.weights = tuple(F(a, shortened[-1]) for a in shortened[:-1])
            assert self.weights == logs
        self.decoded = dict(zip(self.learned, self.weights, strict=True))

    def batch(self, rows):
        keys = dict.fromkeys([self.reference_key, *(k for row in rows for k, _ in row.values())])
        pending = tuple(k for k in keys if k not in self.decoded)
        targets = tuple(dyadic_log(abs(self.raw[k])) for k in pending)
        if self.decoder is None:
            cap = len(self.learned)*self.test_height+3
            answers = [F(x) if abs(x) <= cap else None for x in targets]
        else:
            certs = self.decoder.certificates([Dyadic(self.q*x) for x in targets])
            answers = [dot(cert.coefficients, self.weights)+cert.residual if cert else None
                       for cert in certs]
        self.counters['attempted_mothers'] += len(pending)
        for key, value, answer in zip(pending, targets, answers, strict=True):
            if answer is None:
                old = tuple(dyadic_log(abs(self.raw[k])) for k in self.learned)
                assert all(abs(value-dot(s, old)) > 2 for s in product((-1, 0, 1), repeat=len(old)))
                self.learned.append(key)
                self.counters['restarts'] += 1
                self.rebuild()
                self.stored_triangle = None
                raise Restart
            assert answer == value
            self.decoded[key] = answer
            self.counters['committed_mothers'] += 1


def check_layers():
    sizes = Counter()
    rng = Random(3101)
    stalled = (98137202759001192373, -24845103471904917368, 9862568020574843698,
               -75625839598215333724, 79915422666842922247, -20675079736460220205,
               14350531011893689669, -29804094149166115296)
    low = (0, *(1 << (304*i) for i in range(1, len(stalled))))
    former_stall = tuple((a << 8192)+b for a, b in zip(stalled, low, strict=True))
    assert former_stall[0] == max(map(abs, former_stall))
    # The low digits force all later true scales to stay nonzero. They preserve
    # the first normalization of the original precisely at its guarded grid.
    m = len(stalled)
    old_gain = 1 << 43
    old_envelope = 1 << (32*(m+1)*(2*m+2).bit_length())
    old_coordinate_cap = (1 << (m+2))*(m+1)*old_envelope
    old_rep_cap = (m+1)**2*old_envelope*old_coordinate_cap
    old_inverse = (1 << (2*m+4))*(m+1)**2
    old_grid = power_of_two_ceiling(32*old_gain*old_inverse*(1+old_rep_cap))
    assert [old_grid*x//former_stall[0] for x in former_stall] == [
        old_grid*x//stalled[0] for x in stalled]
    separated = tuple(1 << (700*(i+1)) for i in range(5))
    coupled = (1 << 2000, (1 << 2001)+(1 << 1200), 1 << 600)
    with_smaller_remainder = ((1 << 250)+30, (1 << 251)+75)
    fixtures = ((), (10,), (130,), (-15000,), coupled, separated,
                with_smaller_remainder, former_stall)
    q = 8
    for logs in fixtures:
        m = len(logs)
        decoder = LayeredDecoder(tuple(Dyadic(q*a) for a in logs), q, Dyadic(0), Dyadic(1),
                                 test_block_bits=1 if m == len(stalled) else None)
        signs = list(product((-1, 0, 1), repeat=m)) if m < 6 else [
            tuple(rng.randrange(-1, 2) for _ in logs) for _ in range(64)]
        cases = [(s, dot(s, logs)+r) for s in signs for r in (-2, 0, 2)]
        for start in range(0, len(cases), 32):
            batch = cases[start:start+32]
            outputs = decoder.certificates([Dyadic(q*t) for _, t in batch], sizes,
                                           [s for s, _ in batch])
            for (_, t), cert in zip(batch, outputs, strict=True):
                assert cert is not None and dot(cert.coefficients, logs)+cert.residual == t
        sizes['signed_subset_targets'] += len(cases)
        sizes['layer_count'] += len(decoder.layers)
        sizes['gain_trials'] += decoder.gain_checks
        sizes['nonzero_cross_coefficients'] += sum(sum(a != 0 for a in row) for row in decoder.coupling)
        sizes['nonzero_terminal_lattices'] += decoder.terminal_projection is not None
        volumes_squared = [dot(layer.ordinary_perpendicular, layer.ordinary_perpendicular)
                           for layer in decoder.layers]
        _, end_stars = lll(decoder.terminal_basis)
        assert prod(volumes_squared)*prod(dot(v, v) for v in end_stars) == 1
        if logs == separated:
            assert len(decoder.layers) == m and decoder.terminal_projection is None
        if logs == former_stall:
            assert len(decoder.layers) == m and decoder.terminal_projection is None
            sizes['former_stall_rank'] = m
    assert sizes['nonzero_cross_coefficients'] and sizes['nonleading_nonzero_fields']
    assert sizes['terminal_mod_candidates']
    return dict(sizes)


def check_scalar_models():
    q, exponent = 2, 1100
    for factor in (-1, 1):
        high = (pow2(exponent)*F(3, 4))**factor
        ratios = (F(9, 7), F(7, 9), F(2), F(1, 2), F(8), F(1, 8), F(16), F(1, 16))
        outputs = []
        for wrap in (lambda x: x, lambda x: Unreduced(x.numerator*3, x.denominator*3)):
            # For these rank-one inputs the true quotient ratio is within 1+4/1100.
            # Use a smaller fixed-point grid to materialize the raw integers in both models.
            decoder = LayeredDecoder((wrap(high**q),), q, wrap(F(1)), wrap(F(2)), test_grid=64)
            assert len(decoder.layers) == 1 and decoder.terminal_projection is None
            certs = decoder.certificates([wrap((high*a)**q) for a in ratios])
            for ratio, out in zip(ratios, certs, strict=True):
                if not F(1, 8) <= ratio <= 8:
                    assert out is None
                    continue
                assert out is not None and out.coefficients == (1,)
                t = q*out.residual
                assert t.denominator == 1 and pow2(int(t)) <= ratio**q < pow2(int(t)+1)
            outputs.append(certs)
        assert outputs[0] == outputs[1]
    return dict(rational_targets=32, closed_endpoint_checks=8, negative_scale_inputs=16)


def check_empty_lp():
    from research.stage29 import pay

    count = Counter()
    e = 20000
    for side in (-1, 1):
        rhs = tuple(side*pow2(a) for a in (-e, -3*e//2, -5*e//2))
        chart = LayeredMotherChart(((*rhs, F(1)),), (3,))
        assert not chart.decoded and not chart.learned and chart.stored_triangle is None
        for price in ((0, 0, 0, 0), (-e, -3*e//2, -5*e//2, 0),
                      (-e-2, -3*e//2+1, -5*e//2, 0), (3, -3*e//2, -5*e//2-2, 0)):
            while True:
                try:
                    answer = chart.reply(price)
                except Restart:
                    assert chart.stored_triangle is None
                else:
                    break
            scales = tuple(pow2(-p) for p in price)
            check_chart(chart, answer, scales)
            exact = scaled_basis(chart.rows, scales, answer[2])
            labels = exact_labels(answer[0], answer[2], chart.eps)
            assert labels == exact_labels(exact, answer[2], chart.eps)
            count['checked_charts'] += 1
            if price == (-e, -3*e//2, -5*e//2, 0):
                assert labels[-1] == side
                assert all(0 <= b for b in rhs) if side > 0 else rhs[0] < 0
                count['original_certificates'] += 1
        count.update(chart.counters)

    with patch.object(pay, 'ModularMotherChart', LayeredMotherChart):
        results = [pay.real_tree(side) for side in (-1, 1)]
    assert [r['certificate'] for r in results] == ['infeasible', 'feasible']
    for key in ('actual_quotes', 'cash_updates', 'slot_cuts'):
        count[key] = sum(r[key] for r in results)
    return dict(count)


if __name__ == '__main__':
    result = dict(layers=check_layers(), scalar_models=check_scalar_models(),
                  empty_lp=check_empty_lp())
    print(json.dumps(result, sort_keys=True))
