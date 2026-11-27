"""Finite exact checks of common-direction market clearing and shared path ranks."""

from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, prod
from pathlib import Path
from random import Random
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.check_market_summary import circulation_price
from research.stage22.short import goods_price
from research.stage25.cells import bound_difference


def axes(size):
    return tuple(combinations(range(size + 1), 2))


@dataclass(frozen=True)
class Prior:
    edges: tuple

    def slices(self, left, right):
        if left == right:
            return
        i = bisect_right(self.edges, left) - 1
        while left < right:
            a, b = self.edges[i:i + 2]
            stop = min(b, right)
            yield left, stop, b - a
            left, i = stop, i + 1

    def mass(self, left, right):
        return sum(F(b - a, width) for a, b, width in self.slices(left, right)) / F(len(self.edges) - 1)


@dataclass(frozen=True)
class Group:
    side: int
    goods: tuple
    pivot: tuple | None
    shift: int

    def direction(self, u, v):
        return self.side, self.goods[v - 1], self.goods[u - 1] if u else -1

    def menu(self, point):
        return tuple((i, x + self.shift) for i, x in zip(self.goods, point[1:], strict=True))


def refine(group, radius, cell, cuts):
    """Use exact closure as the finite cross-check for ranked cycle predicates."""
    directions = axes(len(group.goods))
    n = len(group.goods) + 1
    limits = [[0 if i == j else 2 * radius for j in range(n)] for i in range(n)]
    if group.pivot is None:
        for i in range(1, n):
            limits[i][0] = limits[0][i] = radius

    def visit(j, matrix, pieces, signature):
        if j == len(directions):
            yield tuple(pieces), tuple(signature), group.menu(matrix[0])
            return
        u, v = directions[j]
        left, right = cell[j]
        shift = 0 if u else group.shift
        ends = cuts.get(group.direction(u, v), ())
        points = [left]
        points.extend(value - shift for value in ends if left < value - shift < right)
        points.append(right)
        for a, b in zip(points, points[1:]):
            restricted = bound_difference(matrix, u, v, b - 1)
            if restricted is not None:
                restricted = bound_difference(restricted, v, u, -a)
            if restricted is not None:
                yield from visit(j + 1, restricted, [*pieces, (a, b)],
                                 [*signature, bisect_right(ends, a + shift)])

    yield from visit(0, limits, [], [])


def mass(prior, box):
    return prod(prior.mass(a, b) for a, b in box)


def components(prior, groups):
    marginal = defaultdict(list)
    for group, accounts in groups:
        directions = axes(len(group.goods))
        for box, density in accounts:
            factors = [prior.mass(a, b) for a, b in box]
            for j, (u, v) in enumerate(directions):
                direction = group.direction(u, v)
                pivot, shift = (None, 0) if u else (group.pivot, group.shift)
                left, right = box[j]
                marginal[direction, pivot, shift].append(
                    (left, right, density * prod(factors[:j] + factors[j + 1:]))
                )
    return marginal


def component_samples(prior, intervals, count):
    """Exact reference for quantile selection in a frozen, piecewise-uniform prior."""
    edges = sorted({z for a, b, _ in intervals for z in (a, b)})
    pieces = []
    for left, right in zip(edges, edges[1:]):
        density = sum(weight for a, b, weight in intervals if a <= left and right <= b)
        if density:
            for a, b, width in prior.slices(left, right):
                pieces.append((a, b, density / (width * (len(prior.edges) - 1))))

    total = sum((b - a) * rate for a, b, rate in pieces)
    if not total:
        return (), 0
    weight = total / count
    j, prefix = 0, F(0)
    samples = []
    for target in (i * weight for i in range(1, count + 1)):
        a, b, rate = pieces[j]
        while prefix + (b - a) * rate < target:
            prefix += (b - a) * rate
            j += 1
            a, b, rate = pieces[j]
        samples.append((a + ceil((target - prefix) / rate) - 1, weight))

    def cdf(t):
        return sum(max(0, min(t + 1, b) - a) * rate for a, b, rate in pieces)

    test = {t for a, b, _ in pieces for t in (a - 1, a, b - 1, b)}
    test.update(t for sample, _ in samples for t in (sample - 1, sample))
    for t in test:
        observed = sum(w for z, w in samples if z <= t)
        assert abs(observed - cdf(t)) <= weight
    return tuple(samples), len(test)


def common_cuts(prior, groups, count, stats):
    sample = defaultdict(Counter)
    by_direction = defaultdict(list)
    for (direction, _, shift), intervals in components(prior, groups).items():
        tokens, tested = component_samples(prior, intervals, count)
        stats['component_cdf'] += tested
        by_direction[direction].extend((a + shift, b + shift, density, shift)
                                       for a, b, density in intervals)
        for z, w in tokens:
            sample[direction][z + shift] += w

    cuts, mass_bounds = {}, {}
    for direction, weights in sample.items():
        total = sum(weights.values())
        if total == 0:
            continue
        points = []
        index, prefix = 1, F(0)
        for z, w in sorted(weights.items()):
            prefix += w
            while index <= count and prefix >= index * total / count:
                points.append(z)
                index += 1
        cuts[direction] = tuple(sorted({v for z in points for v in (z, z + 1)}))
        components_for_axis = by_direction[direction]
        raw_edges = [p for a, b, _, _ in components_for_axis for p in (a, b)]
        boundaries = sorted({min(raw_edges), max(raw_edges), *cuts[direction]})
        axis_mass = F(0)
        for a, b in zip(boundaries, boundaries[1:]):
            current = F(0)
            for lo, hi, density, shift in components_for_axis:
                start, end = max(a, lo), min(b, hi)
                if start < end:
                    current += density * prior.mass(start - shift, end - shift)
            if b - a > 1:
                assert current <= 3 * total / count
                stats['non_singleton_bands'] += 1
            axis_mass += current
        assert axis_mass == total
        mass_bounds[direction] = total
    return cuts, mass_bounds


def gain(side, menu, price, feedback):
    options = [(0, 0)]
    options.extend((bid - side * price[i], side * feedback[i]) for i, bid in menu)
    highest = max(score for score, _ in options)
    return min(value for score, value in options if score == highest)


def check_market(prior, groups, radius, count, size, stats):
    start = sum(mass(prior, box) * rate for _, accounts in groups for box, rate in accounts)
    cuts, direction_masses = common_cuts(prior, groups, count, stats)
    h = len(axes(len(groups[0][0].goods)))
    assert sum(direction_masses.values()) == h * start

    fine = []
    groups_used = defaultdict(set)
    rep, cash = {}, Counter()
    for group, accounts in groups:
        for box, rate in accounts:
            for cell, sig, menu in refine(group, radius, box, cuts):
                key = group.side, group.goods, sig
                rep.setdefault(key, menu)
                cash[key] += mass(prior, cell) * rate
                groups_used[key].add(group.pivot)
                fine.append((group, cell, key, rate))
    stats['pivot_merges'] += sum(len(pivots) > 1 for pivots in groups_used.values())
    stats['menus'] += len(rep)
    stats['fine_cells'] += len(fine)
    quoted = sum(cash.values())
    assert 0 < quoted <= start
    scale = 8 * len(rep)
    units = {key: int(scale * w / quoted) for key, w in cash.items()}
    assert 0 <= quoted - sum(units.values()) * quoted / scale <= quoted / 8
    menus = [(key[0], a, rep[key]) for key, a in units.items() if a]
    price, optimum, changes = goods_price(menus, size)
    assert optimum == sum(a * max(0, *(b - side * price[i] for i, b in menu))
                          for side, a, menu in menus)
    sample = menus[:6] + menus[len(menus) // 2:len(menus) // 2 + 6] + menus[-6:]
    assert goods_price(sample, size)[1] == circulation_price(sample, size)[1]
    stats['flow_oracles'] += 1
    stats['changes'] += changes

    winner_cuts, bad_bands = {}, {}
    for side, j, i in cuts:
        threshold = side * (price[j] - (0 if i < 0 else price[i]))
        direction = side, j, i
        winner_cuts[direction] = (threshold, threshold + 1)
        boundary = cuts[direction]
        band = bisect_right(boundary, threshold)
        if not 0 < band < len(boundary) or boundary[band] - boundary[band - 1] > 1:
            bad_bands[direction] = band
    survivors = []
    for group, cell, key, rate in fine:
        directions = (group.direction(u, v) for u, v in axes(len(group.goods)))
        bad = any(i == bad_bands.get(d) for d, i in zip(directions, key[2], strict=True))
        for piece, _, menu in refine(group, radius, cell, winner_cuts):
            survivors.append((group.side, menu, key, mass(prior, piece) * rate, bad))
    remaining = sum(w for _, _, _, w, _ in survivors)
    bad_cash = sum(w for _, _, _, w, bad in survivors if bad)
    assert bad_cash <= 3 * sum(direction_masses.values()) / count
    assert 0 <= remaining <= quoted
    stats['first_discard'] += quoted < start
    stats['second_discard'] += remaining < quoted
    for feedback in product((-1, 1), repeat=size):
        assert sum(a * gain(side, menu, price, feedback) for side, a, menu in menus) <= 0
        observed = shadow = F(0)
        for side, menu, key, weight, bad in survivors:
            actual = gain(side, menu, price, feedback)
            representative = gain(side, rep[key], price, feedback)
            if not bad:
                assert actual == representative
                stats['preserved_gains'] += 1
            observed += weight * actual
            shadow += weight * representative
        full_shadow = sum(w * gain(key[0], rep[key], price, feedback) for key, w in cash.items())
        assert full_shadow <= quoted / 8
        assert shadow <= full_shadow + quoted - remaining
        assert abs(observed - shadow) <= 2 * bad_cash
        assert observed <= quoted / 8 + 2 * bad_cash + quoted - remaining
        stats['feedbacks'] += 1
    stats['markets'] += 1


def check_markets(rng):
    stats = Counter()
    for case in range(24):
        radius = (1 << (137 if case % 2 else 8)) + 19
        prior = Prior(tuple(sorted({-2 * radius, 2 * radius + 1, -radius, -radius + 1,
                                    -5, 0, 1, 3, radius - 4, radius})))
        size = 3
        slots = (0, 1) if case % 3 else (1, 1)
        box = ((-radius, radius + 1),) * 3
        groups = []
        for side, layer in product((-1, 1), range(4)):
            anchor = None if layer == 0 else (layer, layer % size)
            offset = 0 if anchor is None else rng.choice((-7, 0, 1, 8, radius // 2))
            goods = slots if layer != 3 else (2, 1)
            group = Group(side, goods, anchor, offset)
            previous = rng.randrange(-16, 12)
            old_dir = group.direction(0, 2)
            accounts = [(child, F(rng.randrange(1, 13), 1 << rng.randrange(6)))
                        for child, _, _ in refine(group, radius, box, {old_dir: (previous,)})]
            groups.append((group, accounts))
        check_market(prior, groups, radius, 3 + case % 4, size, stats)
    assert stats['pivot_merges'] > 0
    assert stats['first_discard'] > 0 and stats['second_discard'] > 0
    return stats


def check_ranks(rng):
    stats = Counter()
    width = 1 << 4096
    graphs, values = [], {}
    for case in range(96):
        pivot = (case % 3, 4 + case % 2)
        labels = (-1, 0, 1, 1, 3)
        witnesses = (0, width + 8, -(width // 2), -(width // 2), width - 17)
        size = len(labels)
        matrix = [[0] * size for _ in range(size)]
        recipes = {}
        for u, v in permutations(range(size), 2):
            anchor = pivot if u == 0 or v == 0 else None
            slack = case % 2 if (u, v) != (3, 2) else case % 3 - 1
            key = (anchor, labels[u], labels[v], slack)
            value = witnesses[v] - witnesses[u] + slack
            values[key] = matrix[u][v] = value
            recipes[u, v] = key
        cycles = []
        for length in range(2, size + 1):
            for cycle in permutations(range(size), length):
                if cycle[0] != min(cycle):
                    continue
                edges = tuple(zip(cycle, (*cycle[1:], cycle[0]), strict=True))
                split = ceil(length / 2)
                left = tuple(recipes[e] for e in edges[:split])
                right = tuple(recipes[e] for e in edges[split:])
                cycles.append((left, right, sum(matrix[u][v] for u, v in edges)))
        rng.shuffle(cycles)
        graphs.append(cycles)

    half_keys = {p for graph in graphs for left, right, _ in graph for p in (left, right)}
    half_values = {p: sum(values[k] for k in p) for p in half_keys}
    ordered = sorted({0, *half_values.values(), *(-v for v in half_values.values())})
    rank = {x: i for i, x in enumerate(ordered)}
    for graph in graphs:
        for left, right, cost in graph:
            a, b = rank[half_values[left]], rank[-half_values[right]]
            assert (a > b) - (a < b) == (cost > 0) - (cost < 0)
            stats['rank_checks'] += 1
            stats['tight_cycles'] += cost == 0
            stats['negative_cycles'] += cost < 0
    stats['shared_half_keys'] = len(half_keys)
    assert stats['tight_cycles'] and stats['negative_cycles']
    return stats


if __name__ == '__main__':
    rng = Random(27027)
    print(json.dumps({'markets': check_markets(rng), 'ranks': check_ranks(rng)}, indent=2, sort_keys=True))
