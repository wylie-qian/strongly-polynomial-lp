"""Exact rank/select and finite LP settlement checks for the bit-cover prior."""

from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from itertools import product
import json
from math import ceil, prod
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage22.short import goods_price
from research.stage26.basis import ShadowChart, check_chart, exact_labels
from research.stage27.flow import Group, axes, gain, mass, refine
from research.stage29.epoch import add_shortest_paths, sign, weight
from research.stage31.catalog import certificate


def bit_flags(width, positions):
    flags = ['0'] * width
    for position in positions:
        flags[width - 1 - position] = '1'
    return ''.join(flags)


@dataclass(frozen=True)
class BitCover:
    active: str
    translation: int

    @property
    def active_bits(self):
        return self.active.count('1')

    @property
    def size(self):
        return 1 << self.active_bits

    @cache
    def rank(self, value):
        """Count supported integers strictly below value."""
        raw = value - self.translation
        if raw <= 0:
            return 0
        if raw.bit_length() > len(self.active):
            return self.size
        prefix = []
        remaining = self.active_bits
        for bit, allowed in zip(f'{raw:0{len(self.active)}b}', self.active, strict=True):
            if allowed == '1':
                prefix.append(bit)
                remaining -= 1
            elif bit == '1':
                higher = ''.join(prefix).ljust(self.active_bits, '0')
                return int(higher or '0', 2) + (1 << remaining)
        return int(''.join(prefix) or '0', 2)

    def select(self, rank):
        if not 0 <= rank < self.size:
            raise IndexError(rank)
        digits = iter(f'{rank:0{self.active_bits}b}')
        return self.translation + int(''.join(next(digits) if flag == '1' else '0'
                                              for flag in self.active), 2)


def signed_occupancy(value):
    """Positions in the signed binary expansion with no adjacent nonzero digits."""
    bits = bin(value)[:1:-1] + '00'
    carry = 0
    occupied = []
    for bit, following in zip(bits, bits[1:]):
        digit = int(bit) + carry
        occupied.append(str(digit % 2))
        carry = digit // 2 if digit != 1 else int(following)
    assert not carry
    return int(''.join(reversed(occupied)), 2)


def occupied_blocks(occupied, padding):
    blocks = []
    for j, bit in enumerate(reversed(bin(occupied)[2:])):
        if bit == '0':
            continue
        if blocks and j <= blocks[-1][1] + padding:
            blocks[-1] = (blocks[-1][0], j + 1)
        else:
            blocks.append((j, j + 1))
    return blocks


def cover_for_anchors(anchors, grid, coefficient_cap, residual_cap, path_cap):
    """The common shift and cover from the integer parts of anchors / grid."""
    bound = (grid + path_cap + 1) * (coefficient_cap * (grid + 1) + ceil(residual_cap) + 3)
    padding = bound.bit_length() + 3
    ordinary = signed = 1
    for anchor in anchors:
        magnitude = int(abs(anchor) // grid)
        ordinary |= magnitude
        signed |= signed_occupancy(magnitude)
    blocks = min((occupied_blocks(mask, padding) for mask in (ordinary, signed)),
                 key=lambda blocks: sum(end-start+padding for start, end in blocks))
    width = blocks[-1][1] + padding
    active = bit_flags(width, (i for start, end in blocks for i in range(start, end + padding)))
    translation = -int(bit_flags(width, (end + padding - 1 for _, end in blocks)), 2)
    bias = 1 + bound * int(bit_flags(width, (end for _, end in blocks)), 2)
    return BitCover(active, translation), bias


def assert_covered(cover, values):
    for value in values:
        assert cover.rank(value + 1) - cover.rank(value) == 1
        assert cover.select(cover.rank(value)) == value


class FrozenCover:
    """A fixed partition with dyadic per-atom masses on the occupied leaves."""

    def __init__(self, cover, cuts):
        self.cover = cover
        edges = sorted({0, cover.size, *(cover.rank(cut) for cut in cuts)})
        counts = [b - a for a, b in zip(edges, edges[1:])]
        units = [1 << (cover.active_bits - (count - 1).bit_length()) for count in counts]
        normalization = sum(n * w for n, w in zip(counts, units, strict=True))
        self.edges = edges
        self.rates = tuple(F(w, normalization) for w in units)
        self.prefix = [F(0)]
        for count, rate in zip(counts, self.rates, strict=True):
            self.prefix.append(self.prefix[-1] + count*rate)
        assert self.prefix[-1] == 1
        assert all(F(1, 2*len(counts)) <= count*rate
                   for count, rate in zip(counts, self.rates, strict=True))

    @cache
    def prefix_at(self, rank):
        if rank == self.cover.size:
            return F(1)
        j = bisect_right(self.edges, rank) - 1
        return self.prefix[j] + (rank - self.edges[j])*self.rates[j]

    def mass(self, left, right):
        return self.prefix_at(self.cover.rank(right)) - self.prefix_at(self.cover.rank(left))

    def quantiles(self, weighted_intervals, bins):
        events = defaultdict(F)
        for left, right, density in weighted_intervals:
            events[self.cover.rank(left)] += density
            events[self.cover.rank(right)] -= density
        boundaries = sorted(set(events).union(self.edges))
        intervals = []
        density = F(0)
        cumulative = F(0)
        for left, right in zip(boundaries, boundaries[1:]):
            density += events[left]
            rate = density*self.rates[bisect_right(self.edges, left)-1]
            if rate:
                start = cumulative
                cumulative += rate*(right-left)
                intervals.append((left, rate, start, cumulative))
        if not cumulative:
            return (), cumulative
        cuts = set()
        j = 0
        for k in range(1, bins):
            target = cumulative * k / bins
            while intervals[j][3] < target:
                j += 1
            left, rate, start, _ = intervals[j]
            value = self.cover.select(left + ceil((target - start)/rate) - 1)
            cuts.update((value, value + 1))
        return tuple(sorted(cuts)), cumulative


def check_rank_and_select():
    rng = Random(32)
    counts = Counter()
    for _ in range(45):
        positions = sorted(rng.sample(range(12), rng.randrange(1, 7)))
        shift = rng.randrange(-200, 201)
        cover = BitCover(bit_flags(12, positions), shift)
        actual = sorted(shift + sum(bit << i for i, bit in zip(positions, bits, strict=True))
                        for bits in product((0, 1), repeat=len(positions)))
        assert [cover.select(i) for i in range(cover.size)] == actual
        for value in range(shift-2, actual[-1]+3):
            assert cover.rank(value) == bisect_left(actual, value)
            counts['rank_calls'] += 1
        counts['selected_atoms'] += len(actual)
        cuts = {rng.randint(actual[0], actual[-1]+1) for _ in range(10)}
        prior = FrozenCover(cover, cuts)
        for _ in range(18):
            a, b = sorted(rng.choices(range(actual[0], actual[-1]+2), k=2))
            oracle_mass = sum(prior.mass(v, v+1) for v in actual if a <= v < b)
            assert prior.mass(a, b) == oracle_mass
            counts['interval_masses'] += 1
    wide = 1 << 4096
    cover, bias = cover_for_anchors((F(4), F(-2*wide + 3, 2)), 2, 6, F(3, 4), 24)
    assert len(cover.active) > 4096 and cover.active_bits < 30
    assert_covered(cover, (bias, bias-wide, wide, -wide, 1, -1))
    for j in (0, 1, cover.size//2, cover.size-1):
        assert cover.rank(cover.select(j)) == j
    alternating = int('10'*2048, 2)
    dense, _ = cover_for_anchors((alternating,), 1, 1, 0, 5)
    assert dense.active_bits == len(dense.active) >= 4096
    return dict(counts, wide_cover_bits=len(cover.active), occupied_wide_bits=cover.active_bits,
                dense_bits=dense.active_bits)


def check_unseen_cofactors():
    wide = 1 << 240
    known, proxy, grid, cap = (F(4), F(2400)), (F(4), F(4*wide)), 4, 9
    rows = ((0, 1, (0, 1), 8, True), (1, 0, (0, -1), 8, False),
            (1, 2, (1, 0), 2, True), (2, 1, (-1, 0), 2, False),
            (2, 0, (0, -1), 8, False))
    hidden = (F(0), F(600), F(601))
    # Rank-one homogeneous slack space of these four original inequalities.
    rhs = [F(2)**int(v) for v in (*known, *hidden[1:])]
    LP = certificate([[] for _ in rhs], rhs, 0, 16)
    assert LP.side == 1 and LP.certificate == ()
    assert all(sum(map(abs, coefs)) + abs(c) <= cap for _, _, coefs, c, _ in rows)
    tested = 0
    for a in range(-3*cap, 3*cap+1):
        for b in range(-(3*cap-abs(a)), 3*cap-abs(a)+1):
            remaining = 3*cap-abs(a)-abs(b)
            for c in range(-remaining, remaining+1):
                assert sign(a*known[0] + b*known[1] + c) == sign(a*proxy[0] + b*proxy[1] + c)
                tested += 1
    extension = add_shortest_paths(3, rows, proxy, grid, 1)
    for data, point in ((known, hidden), (proxy, extension)):
        for row in rows:
            i, j, _, _, strict = row
            difference = point[j] - point[i]
            limit = weight(row, data, grid)
            assert difference <= limit and (not strict or difference < limit)
    cover, bias = cover_for_anchors(proxy, grid, 1, 0, 6*cap)
    demands = [bias + value//1 for value in (*proxy, *extension)]
    assert min(demands) >= 1
    features = [*demands, *(a-b for a, b in product(demands, repeat=2))]
    assert_covered(cover, features)
    return {'type_tests': tested, 'integer_features': len(features), 'unknown_indices': 2,
            'extension': [str(x) for x in extension], 'budget_bits': cover.active_bits}


def check_certificate_bounds():
    rng = Random(320)
    features = 0
    for grid in (1, 12, 64):
        anchors = (F(grid*(1 << 88)-1, 2), F((grid << 187)+1, 3), F(-7, 9))
        cover, bias = cover_for_anchors(anchors, grid, 9, F(11, 7), 15)
        for _ in range(100):
            known = []
            for _ in range(3):
                c = [rng.randrange(-3, 4) for _ in anchors]
                known.append(sum(x*y for x, y in zip(c, anchors, strict=True))
                             + F(rng.randrange(-11, 12), 7))
            weights = [rng.randrange(-3, 4) for _ in known]
            unseen = (sum(a*b for a, b in zip(known, weights, strict=True)) + rng.randrange(-6, 7))/grid
            unseen += F(rng.randrange(-5, 6), 5)
            a, b, c, d = (bias+x//1 for x in (*known, unseen))
            assert min(a, b, c, d) > 0
            assert_covered(cover, (a, b, c, d, a-d, d-a, b-c, d-c))
            features += 8
    return features


def containing_leaf(cuts, v, lower, upper):
    ends = sorted({lower, upper, *(p for p in cuts if lower < p < upper)})
    j = bisect_right(ends, v) - 1
    return ends[j], ends[j+1]


def check_lp_market(side):
    wide = 1 << 240
    original = F(side, 1 << 1200)
    chart = ShadowChart(((F(1), original),), (0,))
    chart.decoded = {(0,): F(0), (1,): F(-wide)}
    cover, bias = cover_for_anchors((-wide,), 1, 1, 0, 12)
    demands = (bias, bias - side*wide)
    directions = (demands[0], demands[1], demands[1] - demands[0])
    assert_covered(cover, (*directions, -directions[-1]))
    groups = [Group(h, (0, 1), None, 0) for h in (-1, 1)]
    radius = max(abs(cover.select(0)), abs(cover.select(cover.size-1)))
    initial_box = ((-radius, radius+1),)*2 + ((-2*radius, 2*radius+1),)
    cuts = set()
    counts = Counter()
    for _ in range(3):
        first = cuts.copy()
        prior = FrozenCover(cover, first)
        accounts = [(group, initial_box, F(1)) for group in groups]
        for _ in range(3):
            start = sum(rate*mass(prior, box) for _, box, rate in accounts)
            marginals = defaultdict(list)
            for group, box, rate in accounts:
                weights = [prior.mass(a, b) for a, b in box]
                for j, (u, v) in enumerate(axes(2)):
                    a, b = box[j]
                    marginals[group.direction(u, v)].append((a, b, rate*prod(weights[:j]+weights[j+1:])))
            bins = 7
            splits = {key: prior.quantiles(intervals, bins)[0] for key, intervals in marginals.items()}
            cuts.update(p for split in splits.values() for p in split)
            fine = []
            bids, representatives = Counter(), {}
            for group, box, rate in accounts:
                for cell, signature, menu in refine(group, radius, box, splits):
                    principal = rate*mass(prior, cell)
                    if principal:
                        key = group.side, signature
                        fine.append((group, cell, rate))
                        bids[key] += principal
                        representatives.setdefault(key, menu)
            quoted = sum(bids.values())
            unit = quoted / (32*len(bids))
            menus = [(key[0], int(w/unit), representatives[key]) for key, w in bids.items()]
            price, energy, _ = goods_price(menus, 2)
            assert energy == sum(w*max(0, *(b-h*price[i] for i, b in menu)) for h, w, menu in menus)
            limits = {}
            for h, j, i in marginals:
                threshold = h*(price[j] - (price[i] if i >= 0 else 0))
                limits[h, j, i] = (threshold, threshold+1)
            cuts.update(p for limit in limits.values() for p in limit)
            reply = chart.reply(price)
            check_chart(chart, reply, chart.scales)
            labels = exact_labels(reply[0], reply[2], chart.eps)
            scores = tuple(b-side*p for b, p in zip(demands, price, strict=True))
            assert all(labels[i] == side for i, s in enumerate(scores) if s >= max(scores)-2)
            assert sum(w*gain(h, menu, price, labels) for h, w, menu in menus) <= 0
            fee = F(6, bins) + F(1, 32)
            returned, actual_gain = F(0), F(0)
            accounts = []
            for group, box, rate in fine:
                for cell, _, menu in refine(group, radius, box, limits):
                    principal = rate*mass(prior, cell)
                    if principal:
                        payment = gain(group.side, menu, price, labels)
                        returned += principal
                        actual_gain += principal*payment
                        accounts.append((group, cell, rate*(1+F(1, 4)*(payment-fee))))
            assert returned <= quoted <= start
            assert actual_gain <= fee*start + start-returned
            assert sum(rate*mass(prior, cell) for _, cell, rate in accounts) <= start
            for j, value in enumerate(directions):
                a, b = initial_box[j]
                old = containing_leaf(first, value, a, b)
                new = containing_leaf(cuts, value, a, b)
                old_count = cover.rank(old[1])-cover.rank(old[0])
                new_count = cover.rank(new[1])-cover.rank(new[0])
                assert 1 <= new_count <= old_count
                assert prior.mass(*new) == prior.mass(*old)*F(new_count, old_count)
                counts['frozen_mass_checks'] += 1
            assert any(group.side == side and all(a <= v < b for (a, b), v in zip(cell, directions))
                       for group, cell, _ in accounts)
            counts.update(quotes=1, settled_cells=len(accounts), wide_prices=max(map(abs, price)) > wide//2)
    hinge = chart.reply((wide, 0))
    check_chart(chart, hinge, chart.scales)
    assert exact_labels(hinge[0], hinge[2], chart.eps) == (side, side)
    # Target column is the first in the quote chart and the last in the original LP helper.
    result = certificate([[]], [original], 0, 8)
    assert result.side == side
    if side < 0:
        assert result.certificate[0]*original == -1
    else:
        assert result.certificate == () and original >= 0
    return dict(counts, side=side, budget_bits=cover.active_bits,
                ambient_bits=len(cover.active), hinge_checks=1)


if __name__ == '__main__':
    print(json.dumps({'rank_select': check_rank_and_select(), 'extension': check_unseen_cofactors(),
                      'coefficient_and_residual_checks': check_certificate_bounds(),
                      'market': [check_lp_market(side) for side in (-1, 1)]}, sort_keys=True))
