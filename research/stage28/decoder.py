"""Exact checks for batched modular projection and variable-radix targets."""

from collections import Counter
from fractions import Fraction as F
from itertools import chain, product
from math import lcm, prod
from pathlib import Path
from random import Random
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage17.check_compress import dot, lll, one
from research.stage17.real_trace import Restart
from research.stage21.check_calibration_digits import Result, direct_power
from research.stage24 import pooled
from research.stage24.calibration import PowerTable
from research.stage25.calibration import join_limbs, limbs, rectangular_product, scaled_log
from research.stage26.basis import (
    LiftParameters, bounded_chart, check_chart, determinant, dyadic_log, exact_labels,
    newton_chart, pow2, scaled_rows,
)
from research.stage27.decoder import ModularMotherChart, ModularProjection, PeeledResidual


class BatchProjection:
    def __init__(self, engine):
        self.engine = engine
        size = len(engine.residues)
        lattice = [one(i, size)+(engine.scale*a,) for i, a in enumerate(engine.residues)]
        lattice.append((0,)*size+(engine.scale*engine.modulus,))
        basis, _ = lll(lattice)
        beta = engine.modulus.bit_length()
        bits = max((2*engine.bound+1).bit_length(), (64*(beta+10)).bit_length())
        self.width = (bits+7)//8
        bits = 8*self.width
        self.base = 1 << bits
        self.depth = max(2, (beta+6+bits-1)//bits)
        scale = self.base**self.depth
        numerator = engine.numerators
        self.signs = tuple(1 if a >= 0 else -1 for a in numerator)
        scaled = tuple(scale*abs(a)//engine.modulus for a in numerator)
        self.count = max(self.depth+1, max((a.bit_length()+bits-1)//bits for a in scaled))
        self.reciprocals = [limbs(a, self.width, self.count) for a in scaled]
        self.basis = [[a % self.base for a in row] for row in tuple(zip(*basis))[:-1]]
        assert self.count < (self.base-1)//32

    def rounded(self, residues):
        targets = [limbs(t, self.width, self.count) for t in residues]
        diagonals = []
        for k in range(self.depth-2, self.depth+1):
            fields = [[target[k-j] if 0 <= k-j < self.count else 0 for target in targets]
                      for j in range(self.count)]
            diagonals.append(rectangular_product(self.reciprocals, fields))
        low, middle, high = diagonals
        base, squared = self.base, self.base**2
        return [[(sign*(low[i][j]+base*middle[i][j]+squared*high[i][j])+squared//2)
                 // squared % base for j in range(len(residues))]
                for i, sign in enumerate(self.signs)]

    def candidates(self, targets):
        if not targets:
            return []
        residues = tuple(t % self.engine.modulus for t in targets)
        lifts = rectangular_product(self.basis, self.rounded(residues))
        base, bound = self.base, self.engine.bound
        results = []
        for column in zip(*lifts):
            x = tuple((a+base//2) % base-base//2 for a in column)
            results.append((x[:-1], x[-1]) if all(abs(a) <= bound for a in x) else None)
        return results

    def accepted_small(self, targets):
        results = []
        for target, candidate in zip(targets, self.candidates(targets), strict=True):
            if candidate is not None:
                c, d = candidate
                powers = self.engine.learned_powers
                if powers is None:
                    equal = target == dot(c, self.engine.weights)+d
                else:
                    equal = pow2(target) == pow2(d)*prod(
                        x**a for x, a in zip(powers, c, strict=True))
                if equal:
                    results.append(candidate)
                    continue
            results.append(None)
        return results


def batch_answers(candidates, weights, q, width):
    if not candidates or not weights:
        return [F(d, q) for _, d in candidates]
    denominator = weights[0].denominator
    for weight in weights[1:]:
        denominator = lcm(denominator, weight.denominator)
    integers = [int(denominator*a) for a in weights]
    count = max(1, (max(abs(a).bit_length() for a in integers)+8*width-1)//(8*width))
    fields = [[(-1 if a < 0 else 1)*v for v in limbs(a, width, count)] for a in integers]
    multiplier = tuple(zip(*(c for c, _ in candidates)))
    numerators = rectangular_product(tuple(zip(*fields)), multiplier)
    return [F(join_limbs(column, width), denominator)+F(d, q)
            for column, (_, d) in zip(zip(*numerators), candidates, strict=True)]


def encode(digits, final, q, radices, modulus=None):
    """Fold the live fields, optionally retaining only a small residue."""
    values = chain((q*d for d in digits), (final,))

    def trim(value):
        if modulus is not None and abs(value) >= modulus:
            return value % modulus
        return value

    def combine(start, end):
        if end-start == 1:
            return trim(next(values)), trim(radices[start])
        middle = (start+end)//2
        a, left = combine(start, middle)
        b, right = combine(middle, end)
        return trim(a*right+b), trim(left*right)

    value, _ = combine(0, len(radices))
    return value if modulus is None else value % modulus


class VariableDigits:
    def __init__(self, factors, scales, caps, tolerance, terminal_cap):
        self.factors = factors
        self.scales = tuple(PowerTable(s, cap) for s, cap in zip(scales, caps, strict=True))
        self.tolerance = tolerance
        self.grid = PowerTable(pow2(prod(factors)), terminal_cap)

    def decode(self, target):
        remainder = target
        digits = []
        for f, table in zip(self.factors, self.scales, strict=True):
            remainder **= f
            negative = remainder < 1
            digit, factor = table.capped_floor(1/remainder if negative else remainder)
            if factor**self.tolerance > table.base:
                if digit == table.cap or (table.base/factor)**self.tolerance > table.base:
                    return Result(tuple(digits), 'digit rejection')
                digit += 1
                factor /= table.base
            digits.append(-digit if negative else digit)
            remainder = 1/factor if negative else factor
        negative = remainder < 1
        magnitude = 1/remainder if negative else remainder
        if magnitude > self.grid.at_cap:
            return Result(tuple(digits), 'terminal rejection')
        digit, factor = self.grid.capped_floor(magnitude)
        return Result(tuple(digits), 'success', -digit-(factor != 1) if negative else digit)


class BatchedMotherChart(ModularMotherChart):
    def rebuild(self):
        super().rebuild()
        self.batch_decoder = BatchProjection(self.decoder)

    def batch(self, rows):
        keys = tuple(dict.fromkeys([self.reference_key, *(key for row in rows for key, _ in row.values())]))
        missing = [key for key in keys if key not in self.decoded]
        self.counters['cache_hits'] += len(keys)-len(missing)
        self.counters['largest_batch'] = max(self.counters['largest_batch'], len(missing))
        for key in missing:
            if key not in self.proxies:
                self.proxies[key] = scaled_log(abs(self.raw[key]), self.q)
        targets = tuple(self.proxies[key] for key in missing)
        candidates = self.batch_decoder.accepted_small(targets)
        self.counters['mother_decodes'] += len(missing)
        first_failure = next((i for i, candidate in enumerate(candidates) if candidate is None), len(missing))
        values = batch_answers(candidates[:first_failure], self.new_weights, self.q, self.batch_decoder.width)
        self.decoded.update(zip(missing[:first_failure], values, strict=True))
        if first_failure < len(missing):
            key = missing[first_failure]
            target = self.proxies[key]
            assert key not in self.learned
            assert all(abs(target-dot(c, self.decoder.weights)) > 3*self.q
                       for c in product((-1, 0, 1), repeat=len(self.learned)))
            self.learned.append(key)
            self.counters['restarts'] += 1
            self.rebuild()
            self.stored_triangle = None
            raise Restart


def raw_triangle(matrix):
    rows, pivots = [], []
    for rank, last in enumerate(matrix):
        if pivots:
            prefix = matrix[:rank]
            factor = determinant([[row[s] for s in pivots] for row in prefix])
            head = tuple(last[s] for s in pivots)
            columns = zip(*newton_chart(prefix, pivots))
            cofactor = [factor*(last[s]-dot(head, column)) for s, column in enumerate(columns)]
        else:
            cofactor = list(last)
        for s, value in enumerate(cofactor):
            reference = determinant([[row[j] for j in (*pivots, s)] for row in matrix[:rank+1]])
            assert value == reference
        pivot = max(range(len(cofactor)), key=lambda s: abs(cofactor[s]))
        assert cofactor[pivot]
        rows.append([a/cofactor[pivot] for a in cofactor])
        pivots.append(pivot)
    return rows, pivots


class SavedCalibration:
    def __init__(self, chart, anchor, window):
        self.chart, self.anchor, self.window = chart, tuple(anchor), window
        rows, self.pivots = chart.triangle(anchor, None)
        ratios, differences = [], []
        for row, top in zip(rows, self.pivots, strict=True):
            score = chart.scores(row, anchor)
            assert score[top] == max(score.values())
            differences.append({s: value-score[top] for s, value in score.items()})
            key, sign = row[top]
            reference = abs(chart.raw[key])*sign
            ratios.append([abs(chart.raw[row[s][0]])*row[s][1]/reference if s in row else F(0)
                           for s in range(chart.n)])
        n = chart.n
        log_n = (n-1).bit_length()
        log_inverse = log_n + 2*n*(log_n+window+2)
        cutoff = -dyadic_log(chart.error)+window+(4096*n*n-1).bit_length()+log_inverse
        spec = LiftParameters(chart.spec.grid_bits, cutoff, chart.spec.log_type, window)
        self.matrix, _, self.groups = scaled_rows(ratios, self.pivots, self.pivots, differences, spec)

    def reply(self, price):
        delta = [p-a for p, a in zip(price, self.anchor, strict=True)]
        if max(delta)-min(delta) > self.window:
            return None
        shifted = [[a*pow2(delta[t]-delta[s]) for s, a in enumerate(row)]
                   for row, t in zip(self.matrix, self.pivots, strict=True)]
        assert abs(determinant([[row[s] for s in self.pivots] for row in shifted])) == 1
        normalized, start = raw_triangle(shifted)
        table, pivots, exchanges = bounded_chart(normalized, start)
        volume = abs(determinant([[row[s] for s in pivots] for row in shifted]))
        assert volume**2*len(self.pivots)**len(self.pivots) >= 1
        grid = self.chart.error/4
        rounded = [tuple(grid*((a/grid+F(1, 2))//1) for a in row) for row in table]
        return rounded, self.chart.dual_chart(rounded, pivots), pivots, tuple(start), exchanges


def check_projection():
    rng = Random(2807)
    checked = Counter()
    for weights in ((), (0,), (4, -11), (31, 39, 127), (333, -790, 27), (2**350, -3**180, 7)):
        for q in (1, 4, 32):
            engine = ModularProjection(weights, q)
            batch = BatchProjection(engine)
            targets = sorted({dot(weights, c)+d for c in product((-1, 0, 1), repeat=len(weights))
                              for d in range(-3*q, 3*q+1)})
            targets.append(engine.modulus*(1+engine.bound*(1+sum(map(abs, weights)))))
            candidates = batch.accepted_small(targets)
            assert all(c is not None for c in candidates[:-1]) and candidates[-1] is None
            assert all(t == dot(c, weights)+d for t, (c, d) in zip(targets[:-1], candidates[:-1], strict=True))
            sample = tuple(rng.randrange(engine.modulus) for _ in range(16))
            for a, row in zip(engine.numerators, batch.rounded(sample), strict=True):
                for t, residue in zip(sample, row, strict=True):
                    x = F(t*a, engine.modulus)
                    shift = ((x-residue)/batch.base+F(1, 2))//1
                    assert abs(x-residue-batch.base*shift) <= F(5, 8)
                    checked['rounded_coordinates'] += 1
            short_weights = tuple(F((-1)**i * (1 << (i*91+67)), 7) for i in range(len(weights)))
            answers = batch_answers(candidates[:-1], short_weights, q, batch.width)
            assert answers == [dot(c, short_weights)+F(d, q) for c, d in candidates[:-1]]
            checked['near_targets'] += len(targets)-1
            checked['exact_alias_rejections'] += 1
    return dict(checked)


def check_peeled():
    q, factors, scales, tolerance = 2, (2, 3, 1), (2000, 100, 5), 8
    prefix = (2, 6, 6)
    bound = 3
    digits = ((2, 0, 0), (-1, 3, 0), (1, -2, 1))
    tails = (F(1), F(3, 4), F(5, 4))
    grids = (0, -1, 0)
    radix = (256, 512, 128, 256)
    caps = (6, 9, 3)
    learned = tuple(pow2(q*dot(row, scales))*a**q for row, a in zip(digits, tails, strict=True))
    powers = tuple(pow2(q*denom*s) for denom, s in zip(prefix, scales, strict=True))
    source = VariableDigits(factors, powers, caps, tolerance, 8)
    verifier = PeeledResidual(q, bound, learned, digits, prefix, powers, grids)
    weights = tuple(encode(row, e, q, radix) for row, e in zip(digits, grids, strict=True))
    checked = Counter()
    for position in product((-1, 0, 1), repeat=3):
        for tail in tails:
            target = pow2(q*dot(position, scales))*tail**q
            answer = source.decode(target)
            assert answer.kind == 'success'
            expected = direct_power(target**prefix[-1], tuple(pow2(q*prefix[-1]*a) for a in scales),
                                    max(caps), tolerance, pow2(prefix[-1]), 8)
            assert answer == expected
            value = encode(answer.digits, answer.grid_numerator, q, radix)
            for modulus in (1, 37, 2**29+19):
                assert encode(answer.digits, answer.grid_numerator, q, radix, modulus) == value % modulus
                checked['streamed_residues'] += 1
            for c in ((0, 0, 0), (1, -1, 0), (0, 1, -1), (1, 0, 0), (0, 0, 1)):
                for d in range(-1, 2):
                    assert verifier.check(target, c, d) == (value == dot(weights, c)+d)
                    checked['exact_peeled_residuals'] += 1
            checked['varied_radix_targets'] += 1
    assert source.decode(pow2(q*7*scales[0])).kind == 'digit rejection'
    assert VariableDigits((), (), (), 8, 8).decode(pow2(9)).kind == 'terminal rejection'
    return dict(checked)


def check_market():
    quotes = 0
    for case in pooled.checks():
        chart = BatchedMotherChart(((1, case['slope_sign']*F(1, 2)),), (0,))
        for event in case['events']:
            if 'returned_price' in event:
                price = event['returned_price']
                reply = chart.reply(price)
                check_chart(chart, reply, [pow2(-a) for a in price])
                assert exact_labels(reply[0], reply[2], chart.eps) == event['actual_labels']
                quotes += 1
    gap = 100_000
    restarts = 0
    for sign in (-1, 1):
        chart = BatchedMotherChart(((1, sign*pow2(-gap)),), (0,))
        try:
            chart.reply((0, 0))
        except Restart:
            restarts += 1
        else:
            raise AssertionError('cold quote must learn an independent log')
        for price in ((0, 0), (gap, 0)):
            check_chart(chart, chart.reply(price), [pow2(-a) for a in price])
    assert (quotes, restarts) == (77, 2)
    return {'market_quotes': quotes, 'cold_restarts': restarts}


def check_warm():
    matrix = ((1, -F(3, 4), -F(3, 4), F(3, 4), 1, 0, 0),
              (0, 1, -F(3, 4), F(3, 4), 0, 1, 0),
              (0, 0, 1, F(3, 4), 0, 0, 1))
    cases = ((matrix, (4, 5, 6), (-5, -5, -5, -5, 5, 5, 5),
              ((0, 0, 0, 0, 0, 0, 0), (0, 0, 0, -101, 0, 0, 0), (0, 110, 52, -4, 7, 0, 2))),
             (((1, F(1, 16), -pow2(-2000)),), (0,), (0, 0, 0),
              ((0, 0, 0), (80, -40, 4), (0, 120, 0))))
    counts = Counter()
    for rows, basis, anchor, shifts in cases:
        chart = BatchedMotherChart(rows, basis)
        saved = SavedCalibration(chart, anchor, 120)
        counters = chart.counters.copy()
        for delta in shifts:
            price = tuple(p+d for p, d in zip(anchor, delta, strict=True))
            returned = saved.reply(price)
            assert returned is not None
            check_chart(chart, returned, [pow2(-p) for p in price])
            counts['warm_quotes'] += 1
            counts['wider_than_old_window'] += max(delta)-min(delta) > chart.n**2
            counts['changed_triangular_start'] += returned[3] != saved.pivots
        outside = (anchor[0]+121, *anchor[1:])
        assert saved.reply(outside) is None and chart.counters == counters
        counts['out_of_window'] += 1
        counts['separate_component_charts'] += len(set(saved.groups)) > 1
    assert counts['wider_than_old_window'] and counts['changed_triangular_start']
    assert counts['separate_component_charts']
    return dict(counts)


if __name__ == '__main__':
    print(json.dumps({'projection': check_projection(), 'peeled': check_peeled(),
                      'market': check_market(), 'warm': check_warm()}, sort_keys=True))
