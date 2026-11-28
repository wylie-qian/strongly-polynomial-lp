"""Exact reference checks for a single triangular decoder across all graph layers."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from functools import total_ordering
from itertools import product
import json
from math import prod
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage17.check_compress import lll, nearest, one, orthogonal, sign_round
from research.stage17.real_trace import Restart, pow2
from research.stage24.calibration import Certificate
from research.stage25.calibration import rectangular_product
from research.stage26.basis import ShadowChart, check_chart, exact_labels, scaled_basis
from research.stage27.decoder import ModularMotherChart
from research.stage28.threshold_audit import soft_labels


def dot(left, right):
    return sum(a*b for a, b in zip(left, right, strict=True))


def power_of_two_ceiling(value):
    return 1 << (value-1).bit_length()


@dataclass(frozen=True, order=True)
class Dyadic:
    """Exact exponent representation used only in tests with enormous dyadic powers."""

    log: int

    def __mul__(self, other):
        return Dyadic(self.log+other.log)

    def __truediv__(self, other):
        return Dyadic(self.log-other.log)

    def __pow__(self, exponent):
        return Dyadic(exponent*self.log)


@total_ordering
@dataclass(frozen=True, eq=False)
class Unreduced:
    """Positive numerator/denominator pair with no fraction cancellation."""

    numerator: int
    denominator: int = 1

    def __eq__(self, other):
        return self.numerator*other.denominator == other.numerator*self.denominator

    def __lt__(self, other):
        return self.numerator*other.denominator < other.numerator*self.denominator

    def __mul__(self, other):
        return Unreduced(self.numerator*other.numerator, self.denominator*other.denominator)

    def __truediv__(self, other):
        return self*Unreduced(other.denominator, other.numerator)

    def __pow__(self, exponent):
        if exponent < 0:
            return Unreduced(self.denominator, self.numerator)**(-exponent)
        return Unreduced(self.numerator**exponent, self.denominator**exponent)


def bounded_log(value, base, unit, multiplier, cap):
    """Floor a signed log quotient, after testing its true absolute value."""
    assert base > unit and multiplier > 0 and cap >= 0
    if value == unit:
        return 0
    negative = value < unit
    magnitude = unit/value if negative else value
    if magnitude == base:
        return (-multiplier if negative else multiplier) if multiplier <= cap else None
    magnitude = magnitude**multiplier
    powers = []
    digit, power = 1, base
    while digit <= cap and power <= magnitude:
        powers.append((digit, power))
        digit, power = 2*digit, power*power
    answer = 0
    for digit, power in reversed(powers):
        if answer+digit <= cap and power <= magnitude:
            answer += digit
            magnitude /= power
    if answer == cap and magnitude > unit:
        return None
    return -answer-int(magnitude != unit) if negative else answer


def monomial(sources, coefficients, unit):
    return prod((value**a for value, a in zip(sources, coefficients, strict=True) if a), start=unit)


def euclidean_size_reduction(rows, stars):
    """Preserve all prefix spans and reduce in the coefficient-space metric."""
    reduced = []
    squared = [dot(v, v) for v in stars]
    for i, row in enumerate(rows):
        for j in range(i-1, -1, -1):
            k = nearest(dot(row, stars[j])/squared[j])
            if k:
                row = tuple(a-k*b for a, b in zip(row, reduced[j], strict=True))
        reduced.append(row)
    actual_stars, mu = orthogonal(reduced)
    assert stars == actual_stars and all(abs(a) <= F(1, 2) for row in mu for a in row)
    return tuple(reduced)


def coordinates(vector, stars, mu):
    """Coordinates of a vector in the given ordered coefficient-lattice basis."""
    answer = [F(0)]*len(stars)
    for i in range(len(stars)-1, -1, -1):
        answer[i] = (dot(vector, stars[i])/dot(stars[i], stars[i])
                     - sum(mu[k][i]*answer[k] for k in range(i+1, len(stars))))
    assert all(a.denominator == 1 for a in answer)
    return tuple(map(int, answer))


@dataclass(frozen=True)
class Layer:
    retained: int
    rank: int
    scale: object
    gain: int
    cap: int
    source_basis: tuple
    normalized_digits: tuple
    graph_stars: tuple


class AdaptedDecoder:
    """Build the entire chain, then decode in one size-reduced integer basis."""

    def __init__(self, sources, q, unit, base):
        self.sources = tuple(sources)
        self.q, self.unit, self.base = q, unit, base
        self.size = m = len(sources)
        self.layers = []
        self.inverse_bound = (1 << (2*m+4))*(m+1)**2
        self.cutoff = 4*(m+1)
        envelope = 1 << (32*(m+1)*(2*m+2).bit_length())
        self.coordinate_cap = (1 << (m+2))*(m+1)*envelope
        self.representative_cap = (m+1)**2*envelope*self.coordinate_cap
        self.stalled_layer = None
        raw_basis = self.build_chain()
        self.complete = raw_basis is not None
        if not self.complete:
            return
        raw_stars, _ = orthogonal(raw_basis)
        assert all(F(1, envelope**2) <= dot(v, v) <= envelope**2 for v in raw_stars)
        self.basis = euclidean_size_reduction(raw_basis, raw_stars)
        self.changed_columns = sum(a != b for a, b in zip(self.basis, raw_basis, strict=True))
        assert all(sum(map(abs, v)) <= (m+1)**2*envelope for v in self.basis)
        self.powers = tuple(monomial(self.sources, row, unit) for row in self.basis)
        self.assemble_triangle()

    def build_chain(self):
        m = self.size
        original = [None]*m
        basis = [one(i, m) for i in range(m)]
        self.terminal_rank, self.residual_cap = 0, 3*self.q
        while basis:
            basis, _ = lll(basis)
            rank = len(basis)
            values = tuple(monomial(self.sources, row, self.unit) for row in basis)
            scale = max(max(z, self.unit/z) for z in values)
            size_bound = max(sum(map(abs, row)) for row in basis)
            gain = power_of_two_ceiling(2*self.cutoff**rank*size_bound)
            if bounded_log(scale, self.base, self.unit, 1, 16*self.q*gain) is not None:
                self.terminal_rank = rank
                self.residual_cap = self.q*(3+16*gain*self.inverse_bound*(1+self.representative_cap))
                original[:rank] = basis
                break
            cap = power_of_two_ceiling(32*gain*self.inverse_bound*(1+self.representative_cap))
            digits = tuple(bounded_log(z, scale, self.unit, cap, cap) for z in values)
            assert all(a is not None for a in digits)
            graph = [tuple(cap*a for a in row)+(gain*digit,)
                     for row, digit in zip(basis, digits, strict=True)]
            lift, _ = lll(graph)
            projected = [tuple(a//cap for a in row[:-1]) for row in lift]
            assert all(a % cap == 0 for row in lift for a in row[:-1])
            stars, _ = orthogonal(tuple(tuple(F(a, cap) for a in row) for row in lift))
            r = max((i+1 for i, star in enumerate(stars) if dot(star, star) <= self.cutoff**2),
                    default=0)
            if r == rank:
                self.stalled_layer = (gain, cap, digits, tuple(dot(v, v) for v in stars))
                return None
            original[r:rank] = projected[r:rank]
            self.layers.append(Layer(r, rank, scale, gain, cap, tuple(basis), digits, tuple(stars)))
            basis = projected[:r]
        return original

    def assemble_triangle(self):
        m = self.size
        self.starts = {layer.rank-1: layer for layer in self.layers}
        self.factor = [F(0)]*m
        self.coupling = [[F(0)]*m for _ in range(m)]
        cap = max((layer.cap for layer in self.layers), default=1)
        self.denominator = power_of_two_ceiling(32*(cap+m*self.coordinate_cap+1))
        self.cross_entries = 0
        for layer in self.layers:
            r, d = layer.retained, layer.rank
            stars, mu = orthogonal(layer.source_basis)
            lift = []
            for b in self.basis[:d]:
                k = coordinates(b, stars, mu)
                assert tuple(sum(a*u for a, u in zip(k, column, strict=True))
                             for column in zip(*layer.source_basis)) == b
                lift.append((*b, F(layer.gain*dot(k, layer.normalized_digits), layer.cap)))
            actual_stars, _ = orthogonal(lift)
            assert tuple(actual_stars[r:]) == layer.graph_stars[r:]
            for i in range(r, d):
                star = actual_stars[i]
                row = tuple(a/dot(star, star) for a in star)
                self.factor[i] = row[-1]/16
                for j in range(i+1, d):
                    self.coupling[i][j] = dot(lift[j], row)
                for j in range(d, m):
                    self.coupling[i][j] = dot(self.basis[j], row[:-1])
                    self.cross_entries += self.coupling[i][j] != 0
        self.fixed_factor = [nearest(self.denominator*a) for a in self.factor]
        self.fixed_coupling = [[nearest(self.denominator*a) for a in row]
                               for row in self.coupling]

    def certificates(self, values, audit=None):
        """Resolve integer coordinates back to front, with batched cross updates."""
        assert self.complete
        if not values:
            return []
        m, n = self.size, len(values)
        grid = self.denominator
        remainder = list(values)
        fields = [[0]*n for _ in range(m)]
        adjustments = [[0]*n for _ in range(m)]
        quotient = [0]*n
        active = [True]*n

        def complete(lo, hi):
            if lo == hi:
                return
            if hi-lo == 1:
                layer = self.starts.get(lo)
                for j in range(n):
                    if not active[j]:
                        continue
                    if layer is not None:
                        quotient[j] = bounded_log(remainder[j], layer.scale, self.unit,
                                                  16*layer.gain, layer.cap)
                        if quotient[j] is None:
                            active[j] = False
                            continue
                    field = self.fixed_factor[lo]*quotient[j]-adjustments[lo][j]
                    digit = (field+grid//2)//grid
                    if audit is not None:
                        exact = self.factor[lo]*quotient[j]-sum(
                            self.coupling[lo][k]*fields[k][j] for k in range(lo+1, m))
                        assert abs(exact-F(field, grid)) < F(1, 16)
                        audit['fixed_point_checks'] += 1
                    if abs(digit) > self.coordinate_cap or 3*abs(field-grid*digit) > grid:
                        active[j] = False
                        continue
                    fields[lo][j] = digit
                    remainder[j] /= self.powers[lo]**digit
                    if audit is not None:
                        audit['streamed_updates'] += 1
                        assert remainder[j] == values[j]/monomial(
                            self.powers, [row[j] for row in fields], self.unit)
                return
            mid = (lo+hi)//2
            complete(mid, hi)
            update = rectangular_product([row[mid:hi] for row in self.fixed_coupling[lo:mid]],
                                         fields[mid:hi])
            for dest, additions in zip(adjustments[lo:mid], update, strict=True):
                for j, a in enumerate(additions):
                    dest[j] += a
            complete(lo, mid)

        complete(self.terminal_rank, m)
        answers = []
        for j, value in enumerate(values):
            residual = (bounded_log(remainder[j], self.base, self.unit, 1, self.residual_cap)
                        if active[j] else None)
            if residual is None:
                answers.append(None)
                continue
            c = tuple(sum(row[j]*a for a, row in zip(column, fields, strict=True))
                      for column in zip(*self.basis))
            assert max(map(abs, c), default=0) <= self.representative_cap
            assert value == remainder[j]*monomial(self.sources, c, self.unit)
            answers.append(Certificate(c, F(residual, self.q)))
        return answers


def dyadic_log(value):
    assert value > 0 and not (value.numerator & (value.numerator-1))
    assert not (value.denominator & (value.denominator-1))
    return value.numerator.bit_length()-value.denominator.bit_length()


class AdaptedMotherChart(ShadowChart):
    """Use the decoder on actual rank-one chart requests with scaled test guards."""

    def __init__(self, rows, basis, test_height=128):
        super().__init__(rows, basis)
        self.test_height = test_height
        self.rebuild()

    def rebuild(self):
        logs = tuple(dyadic_log(abs(self.raw[key])) for key in self.learned)
        self.modular_epoch = False
        if max(map(abs, logs), default=0) < self.test_height:
            self.decoder = None
            self.weights = tuple(map(F, logs))
        else:
            self.decoder = AdaptedDecoder(tuple(Dyadic(self.q*a) for a in logs),
                                          self.q, Dyadic(0), Dyadic(1))
            if not self.decoder.complete:
                self.modular_epoch = True
                self.counters['rank_fallbacks'] += 1
                self.proxies.update((key, self.q*a) for key, a in
                                    zip(self.learned, logs, strict=True))
                ModularMotherChart.rebuild(self)
                return
            self.counters['learned_graph_layers'] += len(self.decoder.layers)
            radius = self.q*self.type_budget*(1+len(logs)*self.decoder.representative_cap
                                              + self.decoder.residual_cap)
            rounded = sign_round((*logs, 1), radius)
            self.weights = tuple(F(x, rounded[-1]) for x in rounded[:-1])
            assert self.weights == tuple(logs)
        self.decoded = dict(zip(self.learned, self.weights, strict=True))

    def batch(self, rows):
        if self.modular_epoch:
            return ModularMotherChart.batch(self, rows)
        keys = dict.fromkeys([self.reference_key, *(key for row in rows for key, _ in row.values())])
        pending = tuple(key for key in keys if key not in self.decoded)
        if not pending:
            return
        targets = [dyadic_log(abs(self.raw[key])) for key in pending]
        if self.decoder is None:
            cap = len(self.learned)*self.test_height+3
            answers = [F(x) if abs(x) <= cap else None for x in targets]
        else:
            certs = self.decoder.certificates([Dyadic(self.q*x) for x in targets])
            answers = [dot(cert.coefficients, self.weights)+cert.residual if cert else None
                       for cert in certs]
        self.counters['computed_mothers'] += len(pending)
        for key, value, answer in zip(pending, targets, answers, strict=True):
            if answer is None:
                learned_logs = tuple(dyadic_log(abs(self.raw[k])) for k in self.learned)
                assert all(abs(value-dot(s, learned_logs)) > 2
                           for s in product((-1, 0, 1), repeat=len(self.learned)))
                self.learned.append(key)
                self.counters['restarts'] += 1
                self.rebuild()
                self.stored_triangle = None
                raise Restart
            assert answer == value
            self.decoded[key] = answer
            self.counters['committed_mothers'] += 1


def graph_checks():
    counts = Counter()
    size = 5
    long_logs = tuple(1 << (1024*(i+1)) for i in range(size))
    coupled_logs = (1 << 2048, (1 << 2049)+(1 << 1024), 1 << 512)
    fixtures = ((), (100, 200), (10000,), (10000, 1000000),
                (100000, 163210, 177090), (10000, 3200000, 6400000), coupled_logs, long_logs)
    for logs in fixtures:
        m, q = len(logs), 8
        decoder = AdaptedDecoder(tuple(Dyadic(q*a) for a in logs), q, Dyadic(0), Dyadic(1))
        counts['layers'] += len(decoder.layers)
        counts['cross_layer_nonzero_entries'] += decoder.cross_entries
        counts['changed_columns'] += decoder.changed_columns
        if logs == long_logs:
            assert len(decoder.layers) == size
            assert all(layer.rank-layer.retained == 1 for layer in decoder.layers)
            counts['maximal_chain_layers'] = len(decoder.layers)
        if logs == coupled_logs:
            assert len(decoder.layers) == 3 and decoder.cross_entries > 0
        targets = {dot(s, logs)+r: s for s in product((-1, 0, 1), repeat=m) for r in (-2, 0, 2)}
        values = [Dyadic(q*t) for t in sorted(targets)]
        certs = decoder.certificates(values, counts)
        for value, cert in zip(values, certs, strict=True):
            assert cert is not None and q*(dot(cert.coefficients, logs)+cert.residual) == value.log
            if logs == long_logs:
                assert cert.coefficients == targets[value.log//q]
            counts['signed_subset_targets'] += 1

    for value in (F(1, 8), F(7, 8), F(1), F(8), F(9), F(1, 9), F(8001, 1000), F(1000, 8001)):
        result = bounded_log(value, F(2), F(1), 1, 3)
        assert (result is None) == (not F(1, 8) <= value <= 8)
        if result is not None:
            assert pow2(result) <= value < pow2(result+1)
        counts['closed_caps'] += 1

    q = 4
    anchor = pow2(300)*F(3, 4)
    ratios = (F(3, 4), F(5, 4), F(1, 2), F(2))
    rational_answers = []
    for constructor in (F, Unreduced):
        source = constructor(3*(1 << 300), 4)**q
        decoder = AdaptedDecoder((source,), q, constructor(1), constructor(2))
        assert len(decoder.layers) == 1
        targets = tuple(constructor((anchor*v).numerator*3, (anchor*v).denominator*3)**q
                        for v in ratios)
        answers = decoder.certificates((*targets, constructor(1 << 150)**q), counts)
        for v, cert in zip(ratios, answers[:-1], strict=True):
            assert cert is not None and cert.coefficients == (1,)
            numerator = int(q*cert.residual)
            assert pow2(numerator) <= v**q < pow2(numerator+1)
            counts['non_dyadic_graph_targets'] += 1
        assert answers[-1] is None
        counts['non_dyadic_rejections'] += 1
        rational_answers.append(answers)
    assert rational_answers[0] == rational_answers[1]

    decoder = AdaptedDecoder((Dyadic(q*(1 << 16)),), q, Dyadic(0), Dyadic(1))
    layer, = decoder.layers
    far = Dyadic(layer.cap*layer.scale.log)
    large_coordinate = Dyadic(2*decoder.coordinate_cap
                              *(layer.gain**2+1)*layer.scale.log//layer.gain**2)
    valid = Dyadic(layer.scale.log)
    assert decoder.certificates((far, large_coordinate, valid)) == [
        None, None, Certificate((1,), F(0)),
    ]
    counts['mixed_accepted_and_rejected_batch'] = 3
    return dict(counts)


def rank_guard_checks():
    leading = (98137202759001192373, -24845103471904917368, 9862568020574843698,
               -75625839598215333724, 79915422666842922247, -20675079736460220205,
               14350531011893689669, -29804094149166115296)
    m, q = len(leading), 8
    minimum = min(abs(dot(s, leading)) for s in product((-1, 0, 1), repeat=m) if any(s))
    assert minimum == 103182317992823407
    bound = 1 << 8192
    ratio = 4*(m+1)*bound
    low_digits = (0, *(ratio**i for i in range(1, m)))
    high_base = 1 << (low_digits[-1].bit_length()+2*bound.bit_length())
    logs = tuple(high_base*a+b for a, b in zip(leading, low_digits, strict=True))
    assert max(map(abs, logs)) == logs[0]
    for i, low in enumerate(low_digits[1:], start=1):
        # A nonzero leading digit cannot be canceled by any permitted lower part.
        assert high_base-(i*bound*low_digits[i-1]+low) > bound
        # Even a matching leading digit leaves too large a true remainder.
        assert low-i*bound*low_digits[i-1] > bound

    decoder = AdaptedDecoder(tuple(Dyadic(q*a) for a in logs), q, Dyadic(0), Dyadic(1))
    assert not decoder.complete and not decoder.layers
    gain, cap, digits, squared = decoder.stalled_layer
    assert gain == 1 << 43
    assert high_base > 2*cap*low_digits[-1]
    assert digits == tuple(cap*a//leading[0] for a in leading)
    assert [a//1 for a in squared] == [1904, 3504, 2911, 2604, 1872, 1394, 1247, 1167]
    assert squared[-1] <= decoder.cutoff**2 < max(squared)
    return {'stalled_graph_rank': m, 'rank_guard_activations': 1,
            'separated_low_digits': len(low_digits)-1, 'minimum_leading_relation': minimum}


def chart_checks():
    counts = Counter()
    e = 20000
    for side in (-1, 1):
        rhs = tuple(side*pow2(a) for a in (-e, -3*e//2, -5*e//2))
        chart = AdaptedMotherChart(((*rhs, F(1)),), (3,))
        assert not chart.learned and not chart.decoded
        accepted = []
        for price in ((0, 0, 0, 0), (-e, -3*e//2, -5*e//2, 0),
                      (-e-2, -3*e//2+1, -5*e//2, 0), (3, -3*e//2, -5*e//2-2, 0)):
            while True:
                try:
                    reply = chart.reply(price)
                except Restart:
                    counts['cold_rebuilds'] += 1
                    assert chart.stored_triangle is None
                else:
                    break
            scales = [pow2(-p) for p in price]
            check_chart(chart, reply, scales)
            exact = scaled_basis(chart.rows, scales, reply[2])
            labels = exact_labels(reply[0], reply[2], chart.eps)
            assert labels == exact_labels(exact, reply[2], chart.eps)
            accepted.append(price)
            counts['accepted_original_charts'] += 1
            if price == (-e, -3*e//2, -5*e//2, 0):
                assert labels[3] == side
                if side > 0:
                    assert all(0 <= b for b in rhs)
                else:
                    assert rhs[0] < 0
                counts['original_certificates'] += 1
        assert len(accepted) == 4
        counts.update(chart.counters)

    for side in (-1, 1):
        chart = AdaptedMotherChart(((F(1), F(side)),), (0,))
        assert not chart.learned and not chart.decoded
        labels, _ = soft_labels(chart, (0, 0))
        assert labels == (side, side)
        counts['zero_history_strong_labels'] += 2
    return dict(counts)


def empty_market_checks():
    from research.stage29 import pay

    # Use the unchanged small market tree with this stage's actual chart interface.
    with patch.object(pay, 'ModularMotherChart', AdaptedMotherChart):
        results = [pay.real_tree(side) for side in (-1, 1)]
    assert [r['certificate'] for r in results] == ['infeasible', 'feasible']
    totals = {k: sum(r[k] for r in results) for k in ('actual_quotes', 'cash_updates', 'slot_cuts')}
    # The exact eight-dimensional guard is exercised in rank_guard_checks.
    # Inject its rejection at a small chart to run the downstream fallback
    # with an explicitly materialized rational matrix and ordinary price.
    with patch.object(AdaptedDecoder, 'build_chain', return_value=None):
        chart = AdaptedMotherChart(((pow2(-1000), F(1)),), (1,))
        while True:
            try:
                reply = chart.reply((0, 0))
            except Restart:
                continue
            break
        assert chart.modular_epoch and chart.counters['rank_fallbacks'] == 1
        check_chart(chart, reply, (F(1), F(1)))
    return dict(totals, injected_stall_fallback_quotes=1)


if __name__ == '__main__':
    print(json.dumps({'graph': graph_checks(), 'charts': chart_checks(),
                      'empty_markets': empty_market_checks(), 'rank_guard': rank_guard_checks()}, sort_keys=True))
