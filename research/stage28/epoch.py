"""Check observed learning budgets, bounded log scales, and prefix replay."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage26.basis import ShadowChart, check_chart, exact_labels, pow2
from research.stage25.calibration import Restart
from research.stage27.decoder import ModularProjection
from research.stage27.rates import FLOW_SLACK, certified_trees, decimal9, schedule


def dyadic_power_at_most(exponent, value):
    """Compare with 2**exponent, stopping the prefix calculation above value."""
    result = 1
    for bit in bin(exponent)[2:]:
        result = result * result * (2 if bit == '1' else 1)
        if result > value:
            return False
    return result <= value


def bounded_log_floor(value, q, bound):
    """Return floor(q*log2(value)) when the absolute log is at most bound."""
    negative = value < 1
    power = (1 / value if negative else value) ** q
    cap = q * bound
    squares = []
    term = 2
    for _ in range(cap.bit_length()):
        if term > power:
            break
        squares.append(term)
        term *= term
    digits = []
    for term in reversed(squares):
        take = power >= term
        digits.append('1' if take else '0')
        if take:
            power /= term
    exponent = int(''.join(digits), 2) if digits else 0
    if power >= 2 or exponent > cap or (exponent == cap and power > 1):
        return None
    return -exponent - int(power != 1) if negative else exponent


def greedy_digits(value, scales, bound):
    """Recover nearest integer digits in [-bound,bound], largest scale first."""
    digits = []
    for scale in reversed(scales):
        doubled = value * value
        if doubled < scale ** (-2 * bound - 1) or doubled >= scale ** (2 * bound + 1):
            return None, value
        lower, upper = -bound, bound
        while lower < upper:
            middle = (lower + upper) // 2
            if doubled < scale ** (2 * middle + 1):
                upper = middle
            else:
                lower = middle + 1
        digits.append(lower)
        value /= scale ** lower
    return tuple(reversed(digits)), value


class SeparatedScales:
    def __init__(self, *, q, base_residual, gap, dimension_bound):
        self.q = q
        self.base_residual = base_residual
        self.gap = gap
        self.dimension_bound = dimension_bound
        self.scales = ()
        self.learned = []

    def insert(self, value):
        magnitude = max(value, 1 / value)
        minimum = self.gap * (self.base_residual + 1)
        if not dyadic_power_at_most(minimum, magnitude):
            return False
        proposed = tuple(sorted((*self.scales, magnitude)))
        if any(left ** self.gap >= right for left, right in zip(proposed, proposed[1:])):
            return False
        self.scales = proposed
        return True

    def decode(self, value):
        digits, remainder = greedy_digits(value, self.scales, self.dimension_bound)
        if digits is None:
            return None
        residual = bounded_log_floor(remainder, self.q, self.base_residual)
        if residual is None:
            return None
        scale = self.base_residual + 1
        score = 0
        for digit in digits:
            scale *= self.gap
            score += digit * scale
        return score + F(residual, self.q)

    def learn(self, value):
        assert self.decode(value) is None
        digits, remainder = greedy_digits(value, self.scales, self.dimension_bound)
        if digits is not None and all(abs(digit) <= 1 for digit in digits) and self.insert(remainder):
            method = 'residual'
        elif self.insert(value):
            method = 'raw'
        else:
            return None
        self.learned.append(value)
        for original in self.learned:
            digits, residual = greedy_digits(original, self.scales, self.dimension_bound)
            assert digits is not None and all(abs(digit) <= 1 for digit in digits)
            assert residual == 1
        return method


class UnsupportedScale(Exception):
    pass


class SeparatedMotherChart(ShadowChart):
    """Attach the scale guard to the real mother stencil and exact scalar exchanges."""

    def __init__(self, rows, original_basis):
        super().__init__(rows, original_basis)
        self.short = SeparatedScales(q=16, base_residual=16, gap=16, dimension_bound=8)

    def batch(self, rows):
        keys = dict.fromkeys([self.reference_key, *(key for row in rows for key, _ in row.values())])
        self.ask(keys, learn=True)

    def ask(self, keys, *, learn):
        for key in keys:
            if key in self.decoded:
                continue
            value = abs(self.raw[key])
            result = self.short.decode(value)
            self.counters['mother_decodes'] += 1
            if result is None:
                if not learn:
                    return False
                method = self.short.learn(value)
                if method is None:
                    raise UnsupportedScale
                self.learned.append(key)
                self.counters[method + '_scales'] += 1
                self.decoded = {}
                self.counters['restarts'] += 1
                raise Restart
            self.decoded[key] = result
        return True


def lower_satisfied(value, bound):
    endpoint, strict = bound
    return value > endpoint if strict else value >= endpoint


def upper_satisfied(value, bound):
    endpoint, strict = bound
    return value < endpoint if strict else value <= endpoint


def stronger_upper(left, right):
    return min(left, right, key=lambda bound: (bound[0], not bound[1]))


class PrefixArchive:
    """Intersect the score-bin conditions for each pair of actual mother minors."""

    def __init__(self, *, audit=False):
        self.keys = {}
        self.ranges = {}
        self.conditions = [] if audit else None

    def append(self, rows, values, price, spec, reference):
        grid = pow2(-spec.grid_bits)
        self.keys[reference] = None
        for row in rows:
            order = {slot: i for i, slot in enumerate(row)}
            scores = {slot: values[key] - price[slot] for slot, (key, _) in row.items()}
            top = max(scores, key=scores.get)
            top_key = row[top][0]
            for slot, (key, _) in row.items():
                self.keys[key] = None
                if slot == top:
                    continue
                price_diff = price[slot] - price[top]
                score_diff = scores[slot] - scores[top]
                lower = None
                if score_diff < -spec.cutoff:
                    upper = (price_diff - spec.cutoff, True)
                else:
                    floor = grid * (score_diff // grid)
                    lower = (price_diff + floor, False)
                    upper = (price_diff + floor + grid, True)
                precedes_top = order[slot] < order[top]
                upper = stronger_upper(upper, (price_diff, precedes_top))
                pair = (key, top_key)
                if self.conditions is not None:
                    self.conditions.append((pair, lower, upper))
                previous_lower, previous_upper = self.ranges.get(pair, (None, upper))
                if lower is not None and previous_lower is not None:
                    lower = max(lower, previous_lower)
                elif lower is None:
                    lower = previous_lower
                self.ranges[pair] = lower, stronger_upper(upper, previous_upper)

    def accepts(self, values):
        for (left, right), (lower, upper) in self.ranges.items():
            value = values[left] - values[right]
            if (lower is not None and not lower_satisfied(value, lower)
                    or not upper_satisfied(value, upper)):
                return False
        return True

    def uncompressed_accepts(self, values):
        assert self.conditions is not None
        for (left, right), lower, upper in self.conditions:
            value = values[left] - values[right]
            if (lower is not None and not lower_satisfied(value, lower)
                    or not upper_satisfied(value, upper)):
                return False
        return True


def check_scale_decoder():
    count = Counter()
    for q, exponent in product((1, 2, 5, 16), range(-12, 13)):
        for mantissa in (F(1), F(5, 4), F(3, 2), F(7, 4)):
            value = pow2(exponent) * mantissa
            got = bounded_log_floor(value, q, 4)
            want = None
            if pow2(-4) <= value <= pow2(4):
                want = max(e for e in range(-4 * q, 4 * q + 1) if pow2(e) <= value ** q)
            assert got == want
            count['exact_bounded_floors'] += 1
    decoder = SeparatedScales(q=8, base_residual=4, gap=16, dimension_bound=8)
    assert decoder.learn(pow2(-1800)) == 'residual'
    assert decoder.learn(pow2(-1900)) == 'residual'
    assert decoder.scales == (pow2(100), pow2(1800))
    assert decoder.learn(pow2(32005)) == 'raw'
    assert decoder.learn(pow2(32030)) is None
    for digits in product(range(-2, 3), repeat=3):
        for tail in range(-4, 5):
            target = pow2(sum(a * b for a, b in zip(digits, (100, 1800, 32005), strict=True)) + tail)
            got = decoder.decode(target)
            weight = tuple(5 * 16**j for j in (1, 2, 3))
            assert got == sum(a * b for a, b in zip(digits, weight, strict=True)) + tail
            count['exact_scale_certificates'] += 1
    count['large_scales'] = len(decoder.scales)
    return count


def check_real_replay():
    matrix = ((1, 0, 1, 1, pow2(-5200)),
              (0, 1, 1, 1 + pow2(-320), 0))
    result = Counter()
    for outer_price, expect_pass in ((10000, True), (-271, False)):
        chart = SeparatedMotherChart(matrix, (0, 1))
        archive = PrefixArchive(audit=True)
        base_price = (0, 0, 0, 0, outer_price)
        try:
            chart.reply(base_price)
        except Restart:
            result['cold_learning'] += 1
        else:
            raise AssertionError('The first large cofactor should force learning')
        previous = []
        for start in range(5):
            price = (-start, -start, start, start, outer_price)
            reply = chart.reply(price)
            check_chart(chart, reply, chart.scales)
            stencil = chart.stored_triangle
            archive.append(stencil[0], chart.decoded, price, chart.spec, chart.reference_key)
            previous.append((price, reply, stencil))
            result['archived_real_quotes'] += 1
        previous_values = dict(chart.decoded)
        chart.stored_triangle = None
        decisive_price = (0, 0, -1, -1, outer_price)
        try:
            chart.reply(decisive_price)
        except Restart:
            result['later_learning'] += 1
        else:
            raise AssertionError('A new cancellation minor must force learning')
        assert chart.ask(archive.keys, learn=False)
        assert len(chart.learned) == 2
        assert previous_values[1, 4] != chart.decoded[1, 4]
        assert archive.accepts(chart.decoded) == archive.uncompressed_accepts(chart.decoded) == expect_pass
        result['archive_accepted' if expect_pass else 'archive_rejected'] += 1
        result['individual_conditions'] += len(archive.conditions)
        result['distinct_ranges'] += len(archive.ranges)
        for delta in range(-10, 11):
            checked = dict(chart.decoded)
            checked[1, 4] += delta * pow2(-chart.spec.grid_bits)
            assert archive.accepts(checked) == archive.uncompressed_accepts(checked)
            result['boundary_perturbations'] += 1
        if expect_pass:
            for price, old_reply, stencil in previous:
                chart.stored_triangle = stencil
                new_reply = chart.reply(price)
                assert new_reply == old_reply
                assert exact_labels(new_reply[0], new_reply[2], chart.eps) == exact_labels(
                    old_reply[0], old_reply[2], chart.eps)
                result['identical_replayed_short_pairs'] += 1
        chart.stored_triangle = None
        new_reply = chart.reply(decisive_price)
        check_chart(chart, new_reply, chart.scales)
        result['retried_actual_quotes'] += 1
    return result


def check_wide_thresholds():
    weights = tuple(-4 * 2**(35 * i) for i in range(1, 5))
    decoder = ModularProjection(weights, 4)
    beta = 4
    thresholds = set()
    checked = 0
    for coefficients in product(range(1, beta + 1), repeat=len(weights)):
        threshold = sum(c * w for c, w in zip(coefficients, weights, strict=True))
        thresholds.add(threshold)
        for residual in (0, -1):
            certificate = decoder.small_certificate(threshold + residual)
            assert certificate is not None
            assert certificate.coefficients == coefficients and certificate.residual == F(residual, 4)
            checked += 1
    ordered = sorted(thresholds)
    assert len(ordered) == beta**len(weights)
    assert all(right - left >= 2**35 for left, right in zip(ordered, ordered[1:]))
    return {'distinct_thresholds': len(thresholds), 'modular_coefficients': checked}


def rounded_up(value):
    return decimal9(F(ceil(value * 10**9), 10**9))


def check_budgets():
    tables = {}
    rates = certified_trees()
    for name, slots in (('mixed', (7, 6)), ('market_bits', (7, 6, 5, 4))):
        base = schedule(name, slots, rates)
        scenarios = (
            ('stage27', F(6), F(4), F(8), F(89, 4)),
            ('observed_learning_5_over_3', F(5), F(10, 3), F(7), F(89, 4)),
            ('separated_scales', F(5), F(3), F(7), F(9)),
            ('separated_with_early_learning', F(4), F(3), F(7), F(9)),
            ('archived_histories', F(5), F(4), F(8), F(89, 4)),
        )
        table = {}
        for title, repeat, width, calibration, rebuilding in scenarios:
            prefix = F(0)
            segments = {}
            peak = F(81, 4) if rebuilding == F(89, 4) else F(7)
            for k, row in zip(slots, base['rows'], strict=True):
                q = F(row['quota'])
                ell = q / row['blocks']
                scan = k + 1 + (k + 1) * ell
                if name == 'mixed':
                    local = max(k + 2, scan, 1 + width)
                else:
                    half = ceil(F(k + 1, 2))
                    local = max(k + width + FLOW_SLACK, scan, 2 + width + 2 * ell,
                                1 + width + half + half * ell, k + width)
                peak = max(peak, local)
                prefix += q
                segments[k] = repeat + prefix + local
            cost = max(rebuilding, repeat + prefix + calibration, *segments.values())
            table[title] = {
                'search_sum_exponent': str(repeat),
                'radius_bits_exponent': str(width),
                'calibration_per_quote_exponent': str(calibration),
                'calibration_total': rounded_up(repeat + prefix + calibration),
                'market_totals': {k: rounded_up(v) for k, v in segments.items()},
                'total': rounded_up(cost),
                'peak_per_quote': rounded_up(peak),
            }
        assert table['stage27']['total'] == base['total']
        assert all(F(row['total']) <= F(base['total']) - 1
                   for key, row in table.items() if key != 'stage27')
        tables[name] = table
    return tables


if __name__ == '__main__':
    print(json.dumps({'scale_decoder': check_scale_decoder(),
                      'real_replay': check_real_replay(),
                      'wide_thresholds': check_wide_thresholds(),
                      'budgets': check_budgets()}, sort_keys=True, indent=2))
