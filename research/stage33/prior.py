"""Exact checks for mixed-radix covers, terminal witnesses and the anchor barrier."""

from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import accumulate, product
import json
from math import ceil, gcd, prod
from pathlib import Path
from random import Random
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage15.check_cactus import basis_tableau, independent_rows
from research.stage31.catalog import certificate
from research.stage31.decoder import (Certificate, Dyadic, LayeredDecoder, LayeredMotherChart, Restart,
                                      bounded_log, check_chart, dot, exact_labels, monomial)
from research.stage32.prior import FrozenCover, assert_covered, cover_for_anchors


class IntervalCatalogue:
    """Exact distinct support of scaled integer intervals at divisible scales."""

    def __init__(self, scales, intervals):
        assert scales[0] == 1 and len(scales) == len(intervals)
        assert all(a < b and b % a == 0 for a, b in zip(scales, scales[1:]))
        self.offset = sum(scale*lo for scale, (lo, _) in zip(scales, intervals, strict=True))
        blocks = []
        for scale, (lo, hi) in zip(scales, intervals, strict=True):
            width = hi-lo
            assert width >= 0
            if blocks and blocks[-1][1]+1 >= scale//blocks[-1][0]:
                previous, extent = blocks[-1]
                blocks[-1] = (previous, extent+(scale//previous)*width)
            else:
                blocks.append((scale, width))
        self.blocks = tuple(blocks)
        self.prefix = tuple(accumulate((w+1 for _, w in blocks), lambda a, b: a*b, initial=1))
        self.size = self.prefix[-1]
        self.active_bits = (self.size-1).bit_length()

    def rank(self, value):
        rest = value-self.offset
        if rest <= 0:
            return 0
        rank = 0
        for (scale, width), prefix in zip(reversed(self.blocks), reversed(self.prefix[:-1]), strict=True):
            digit, rest = divmod(rest, scale)
            rank += min(digit, width+1)*prefix
            if digit > width:
                break
        return rank

    def select(self, index):
        assert 0 <= index < self.size
        value = self.offset
        for scale, width in self.blocks:
            index, digit = divmod(index, width+1)
            value += digit*scale
        return value


def chain_cover(anchors, grid, coefficient_cap, residual_cap, path_cap, max_blocks):
    """Choose a nested scale chain from the integer anchor magnitudes and their neighbors."""
    integers = tuple(int(F(a)/grid) for a in anchors)
    common = gcd(*integers)
    scales = sorted({1, *(g for a in integers for g in (abs(a)-1, abs(a), abs(a)+1) if g > 1),
                     *(q for q in (common,) if q > 1)})
    quotient = {(s, centered): tuple((2*z+s)//(2*s) if centered else int(F(z, s))
                                     for z in integers) for s in scales for centered in (False, True)}
    start = (1, False)
    unit = coefficient_cap*max(grid, path_cap)
    low = max(ceil(coefficient_cap*grid+residual_cap)+1,
              ceil(path_cap*(coefficient_cap+residual_cap+1))+2)

    def envelope(state, digits):
        return unit*max(map(abs, digits), default=0)+(low if state[0] == 1 else 0)

    def alphabet_size(state, bound):
        return 4*bound+2*(state[0] == 1)+1

    adjacent = defaultdict(list)
    for state, left in quotient.items():
        s = state[0]
        for next_state, right in quotient.items():
            t = next_state[0]
            if t > s and t % s == 0:
                bound = envelope(state, (x-(t//s)*y for x, y in zip(left, right, strict=True)))
                adjacent[state].append((next_state, bound, alphabet_size(state, bound)))
    labels = {start: (1, (), ())}
    best = None
    for _ in range(max_blocks):
        following = {}
        for state, (count, chain, bounds) in labels.items():
            terminal = envelope(state, quotient[state])
            candidate = (count*alphabet_size(state, terminal), (*chain, state), (*bounds, terminal))
            if best is None or candidate < best:
                best = candidate
            for next_state, bound, size in adjacent[state]:
                candidate = (count*size, (*chain, state), (*bounds, bound))
                if next_state not in following or candidate < following[next_state]:
                    following[next_state] = candidate
        labels = following
    upper, states, bounds = best
    chain = tuple(s for s, _ in states)
    bias = 1+sum(a*b for a, b in zip(chain, bounds, strict=True))
    widths = [2*b+(j == 0) for j, b in enumerate(bounds)]
    cover = IntervalCatalogue(chain, tuple((-b, b) for b in widths))
    assert cover.size <= upper
    return cover, bias, chain


class CarryCatalogue:
    """Multiset order statistics for explicit digit tables with bounded carries."""

    def __init__(self, radices, alphabets, carry_limit):
        assert len(alphabets) == len(radices)+1 and all(radix >= 2 for radix in radices)
        scales = tuple(accumulate(radices, lambda a, b: a*b, initial=1))
        minima = [min(digits) for digits in alphabets]
        self.offset = dot(scales, minima)
        normalized = [tuple(d-low for d in digits) for digits, low in zip(alphabets, minima, strict=True)]
        last = max(2, max(normalized[-1])+carry_limit+1)
        self.radices = (*radices, last)
        self.scales = scales
        self.size = prod(map(len, normalized))
        self.active_bits = (self.size-1).bit_length()
        self.lower = [(1,)]
        self.tables, self.digits = [], []
        for radix, alphabet in zip(self.radices, normalized, strict=True):
            largest = (len(self.lower[-1])-1+max(alphabet))//radix
            if largest >= carry_limit:
                raise ValueError('carry limit exceeded')
            table = []
            counts = [0]*(largest+1)
            for carry, weight in enumerate(self.lower[-1]):
                outgoing = defaultdict(list)
                for value in alphabet:
                    successor, digit = divmod(value+carry, radix)
                    outgoing[successor].append(digit)
                    counts[successor] += weight
                table.append({s: sorted(values) for s, values in outgoing.items()})
            self.tables.append(table)
            self.digits.append(sorted({d for row in table for digits in row.values() for d in digits}))
            self.lower.append(tuple(counts))
        assert self.lower[-1] == (self.size,)

    def restrict(self, layer, digit, suffix):
        """Count strictly lower continuations and restrict the suffix to equality."""
        smaller = 0
        equal = []
        for count, outgoing in zip(self.lower[layer], self.tables[layer], strict=True):
            continuations = 0
            for successor, digits in outgoing.items():
                left = bisect_left(digits, digit)
                right = bisect_right(digits, digit)
                smaller += count*left*suffix[successor]
                continuations += (right-left)*suffix[successor]
            equal.append(continuations)
        return smaller, tuple(equal)

    def rank(self, value):
        raw = value-self.offset
        if raw <= 0:
            return 0
        digits = []
        for radix in self.radices:
            raw, digit = divmod(raw, radix)
            digits.append(digit)
        if raw:
            return self.size
        rank, suffix = 0, (1,)
        for j in reversed(range(len(self.radices))):
            smaller, suffix = self.restrict(j, digits[j], suffix)
            rank += smaller
        return rank

    def select(self, index):
        assert 0 <= index < self.size
        result, suffix = self.offset, (1,)
        for j in reversed(range(len(self.radices))):
            digits = self.digits[j]
            lo, hi = 0, len(digits)
            while lo < hi:
                mid = (lo+hi)//2
                smaller, equal = self.restrict(j, digits[mid], suffix)
                through = smaller+dot(self.lower[j], equal)
                if through > index:
                    hi = mid
                else:
                    lo = mid+1
            digit = digits[lo]
            skipped, suffix = self.restrict(j, digit, suffix)
            index -= skipped
            result += self.scales[j]*digit
        return result


class TerminalWitnesses:
    """Search the ternary vectors in one coset using only terminal pivot slots."""

    def __init__(self, decoder):
        self.decoder = decoder
        self.basis = decoder.terminal_basis
        rows = tuple(zip(*self.basis))
        self.slots = independent_rows(rows)
        rank = len(self.slots)
        augmented = [(*rows[i], *(int(k == j) for j in range(rank)))
                     for k, i in enumerate(self.slots)]
        reduced = basis_tableau(augmented, range(rank))
        self.inverse = tuple(tuple(row[rank:]) for row in reduced)

    def find(self, raw, candidate):
        if candidate is None:
            return None
        c = candidate.coefficients
        for signs in product((-1, 0, 1), repeat=len(self.slots)):
            pivot = tuple(c[i]-s for i, s in zip(self.slots, signs, strict=True))
            coords = tuple(dot(row, pivot) for row in self.inverse)
            if any(x.denominator != 1 for x in coords):
                continue
            coords = tuple(map(int, coords))
            s = c
            if self.basis:
                s = tuple(x-dot(coords, col) for x, col in zip(c, zip(*self.basis), strict=True))
            if any(x not in (-1, 0, 1) for x in s):
                continue
            decoder = self.decoder
            residual = raw/monomial(decoder.sources, s, decoder.unit)
            floor = bounded_log(residual, decoder.base, decoder.unit, 1, 3*decoder.q)
            if floor is not None:
                return tuple(s), F(floor, decoder.q)
        return None


def check_catalogues():
    rng = Random(33)
    counts = Counter()
    for _ in range(65):
        radices = tuple(rng.randint(2, 6) for _ in range(rng.randrange(1, 6)))
        scales = tuple(accumulate(radices, lambda a, b: a*b, initial=1))
        intervals = []
        for _ in scales:
            lower = rng.randint(-5, 3)
            intervals.append((lower, lower+rng.randrange(5)))
        full = IntervalCatalogue(scales, intervals)
        actual = sorted({dot(scales, digits) for digits in product(*(range(a, b+1) for a, b in intervals))})
        assert full.size == len(actual)
        assert [full.select(i) for i in range(full.size)] == actual
        counts['overlap_merges'] += len(scales)-len(full.blocks)
        counts['distinct_selected'] += len(actual)
        alphabet = [tuple(rng.randrange(-4, 9) for _ in range(rng.randrange(1, 5))) for _ in scales]
        carry = CarryCatalogue(radices, alphabet, 32)
        weighted = sorted(dot(scales, ds) for ds in product(*alphabet))
        assert [carry.select(i) for i in range(carry.size)] == weighted
        counts['multiset_selected'] += len(weighted)
        for cover, oracle in ((full, actual), (carry, weighted)):
            boundaries = {x+i for x in oracle for i in (-1, 0, 1)}
            for cut in boundaries:
                assert cover.rank(cut) == bisect_left(oracle, cut)
            counts['strict_ranks'] += len(boundaries)
            prior = FrozenCover(cover, sorted(boundaries)[::9])
            for _ in range(5):
                a, b = sorted(rng.choices(sorted(boundaries), k=2))
                expected = sum(prior.mass(x, x+1) for x in set(oracle) if a <= x < b)
                assert prior.mass(a, b) == expected
                counts['frozen_masses'] += 1
                cuts, cash = prior.quantiles(((a, b, F(1)),), 7)
                assert cash == expected
                ends = sorted({a, b, *(p for p in cuts if a < p < b)})
                assert all(prior.mass(l, h) <= cash/7 for l, h in zip(ends, ends[1:]) if h-l > 1)
                counts['frozen_quantiles'] += bool(cash)

    weights = (1, 2, 2, 5)
    reducible = tuple((0, a << (len(weights)-j)) for j, a in enumerate(weights))
    carry = CarryCatalogue((2,)*3, reducible, 200)
    for target in range(sum(weights)+2):
        threshold = target << len(weights)
        expected = sum(dot(weights, bits) == target for bits in product((0, 1), repeat=len(weights)))
        assert carry.rank(threshold+1)-carry.rank(threshold) == expected
        counts['subset_sum_thresholds'] += 1

    dense = int('10'*2048, 2)
    third = dense*(dense+5)
    integers = (dense, -3*dense+2, 5*dense-4, third, 2*third+7*dense+3)
    grid = 3
    anchors = tuple(grid*F(a) for a in integers)
    sparse, _ = cover_for_anchors(anchors, grid, 6, F(5, 4), 17)
    cover, bias, chain = chain_cover(anchors, grid, 6, F(5, 4), 17, 3)
    assert cover.active_bits < 45 and sparse.active_bits > 4096
    assert chain == (1, dense, third)
    for _ in range(100):
        y = [sum(rng.choice((-1, 0, 1))*a for a in anchors)+F(rng.randrange(-5, 6), 4)
             for _ in range(3)]
        x = (3*y[0]-5*y[1]+2*y[2]+7)/grid-F(1, 7)
        demands = tuple(bias+v//1 for v in (*y, x))
        assert min(demands) > 0
        assert_covered(cover, (*demands, *(a-b for a, b in product(demands, repeat=2))))
        counts['wide_features'] += 20
    return dict(counts, ordinary_mask_bits=sparse.active_bits, mixed_radix_bits=cover.active_bits,
                radix_chain_length=len(chain))


def check_witnesses():
    q = 8
    counts = Counter()
    for logs in ((10,), (27, 47, 52), ((1 << 250)+30, (1 << 251)+75),
                 (1 << 650, 1 << 1300, 1 << 1950)):
        decoder = LayeredDecoder(tuple(Dyadic(q*v) for v in logs), q, Dyadic(0), Dyadic(1))
        solver = TerminalWitnesses(decoder)
        signs = tuple(product((-1, 0, 1), repeat=len(logs)))
        queries = [dot(logs, s)+r for s in signs for r in (-2, 0, 2)]
        queries.extend((19, 102, -49, sum(map(abs, logs))+4))
        raw = [Dyadic(q*v) for v in queries]
        for target, represented, candidate in zip(queries, raw, decoder.certificates(raw), strict=True):
            answer = solver.find(represented, candidate)
            has_witness = any(abs(target-dot(s, logs)) <= 2 for s in signs)
            if answer is None:
                assert not has_witness
                counts['safe_rejections'] += 1
            else:
                s, residual = answer
                assert s in signs and dot(s, logs)+residual == target and abs(residual) <= 3
                counts['certified_targets'] += 1
                counts['positive_terminal_rank'] += bool(decoder.terminal_basis)
            assert not has_witness or answer is not None
            counts['target_queries'] += 1
    return dict(counts)


def check_guarded_lp():
    counts = Counter()
    ordinary = LayeredDecoder.certificates

    def restrict(decoder, targets, audit=None, witnesses=None):
        fallback = ordinary(decoder, targets, audit, witnesses)
        verifier = TerminalWitnesses(decoder)
        assert 3**len(verifier.slots) <= 9
        answers = []
        for raw, candidate in zip(targets, fallback, strict=True):
            signed_witness = verifier.find(raw, candidate)
            counts['new_safe_rejections'] += candidate is not None and signed_witness is None
            counts['checked_ternary_certificates'] += signed_witness is not None
            answers.append(Certificate(*signed_witness) if signed_witness is not None else None)
        return answers

    with patch.object(LayeredDecoder, 'certificates', restrict):
        for side in (-1, 1):
            rhs = tuple(F(side, 1 << a) for a in (60, 120, 180)) + (F(0),)*5
            chart = LayeredMotherChart(((*rhs, F(1)),), (8,), test_height=40)
            for price in ((0,)*9, (-60, -120, -180)+(0,)*6):
                while True:
                    try:
                        reply = chart.reply(price)
                    except Restart:
                        assert chart.stored_triangle is None
                    else:
                        break
                check_chart(chart, reply, chart.scales)
                counts['successful_real_charts'] += 1
            assert chart.learned == [(0,), (1,)] and chart.decoded[(2,)] == -180
            assert exact_labels(reply[0], reply[2], chart.eps)[8] == side
            actual = certificate([[] for _ in rhs], rhs, 0, 16)
            assert actual.side == side
            counts['raw_certificates'] += 1
            counts['real_learnings'] += len(chart.learned)
    assert counts['new_safe_rejections'] == 4
    return dict(counts)


def check_anchor_barrier():
    scale = 32768
    tiny = F(1, 1 << scale)
    views = set()
    intervals = []
    counts = Counter()
    for target_log in range(8192, 16193, 800):
        epsilon = F(1, 1 << target_log)
        for side in (-1, 1):
            rows = ((1, tiny, 0, 0, 0, 0), (0, 0, 1, 1, 0, 0), (0, 0, 0, 0, 1, side*epsilon))
            chart = LayeredMotherChart(rows, (0, 2, 4), test_height=4*scale)
            try:
                chart.reply((0,)*6)
            except Restart:
                pass
            else:
                raise AssertionError('first filler request should reject')
            views.add((tuple(chart.learned), tuple(chart.weights), chart.counters['restarts']))
            assert chart.decoder is None and chart.weights == (F(-scale),)
            gap = chart.spec.cutoff+4
            for price_gap, expected in ((target_log-gap, (1, -1)), (target_log+gap, (-1, 1)),
                                        (target_log, (side, side))):
                quoted = (0, 0, 0, 0, price_gap, 0)
                reply = chart.reply(quoted)
                check_chart(chart, reply, chart.scales)
                assert exact_labels(reply[0], reply[2], chart.eps)[4:6] == expected
                counts['successful_quotes'] += 1
            assert len(chart.learned) == 1 and chart.counters['restarts'] == 1
            # The middle block repeats y >= 0, so the primal and dual ranks are both three.
            actual = certificate([[-1, 0], [-tiny, 0], [0, -1], [0, -1], [0, 0]],
                                 [0, 0, 0, 0, side*epsilon], 2, 32)
            assert actual.side == side
            counts['original_lp_certificates'] += 1
        intervals.append((target_log-gap+3, target_log+gap-3))
    assert len(views) == 1
    assert all(hi < lo for (_, hi), (lo, _) in zip(intervals, intervals[1:]))
    return dict(counts, disjoint_required_bands=len(intervals), common_chart_states=len(views))


if __name__ == '__main__':
    print(json.dumps({'catalogues': check_catalogues(), 'witnesses': check_witnesses(),
                      'guarded_lp': check_guarded_lp(), 'anchor_barrier': check_anchor_barrier()}, sort_keys=True))
