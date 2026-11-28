"""Finite checks for star predicates, bundled color selection, and actual LP labels."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, exp, log1p, sqrt
from pathlib import Path
from random import Random
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import menu_gain
from research.stage24.cold import ray
from research.stage28.market import feedback_cut, winner_set


def color_groups(groups, vertices, colors):
    """Exact finite version of the scalar conditional-expectation coloring."""
    assert colors & (colors - 1) == 0
    touches = [tuple(sorted({v for i, j in edges for v in (i, j)})) for edges in groups]
    assigned, remaining = Counter(), Counter()
    copies = []
    for tags in touches:
        group = []
        for vertex in tags:
            copy = vertex, assigned[vertex] // colors
            group.append(copy)
            assigned[vertex] += 1
            remaining[copy] += 1
        copies.append(group)
    assert all(0 < n <= colors for n in remaining.values())
    increases = {copy: Counter() for copy in remaining}
    powers = [F(colors + 1, colors) ** i for i in range(colors + 1)]

    def potential():
        return sum(powers[left] * (colors + increases[copy][1])
                   for copy, left in remaining.items())

    initial = potential()
    coloring = []
    loads = Counter()
    for group in copies:
        node, span = 1, colors
        factors = {copy: powers[remaining[copy] - 1] for copy in group}
        while span > 1:
            span //= 2
            children = (2 * node, 2 * node + 1)
            node = min(children, key=lambda child: sum(
                factors[copy] * (span + increases[copy][child]) for copy in group))
        color = node - colors
        before = potential()
        for copy in group:
            tree = increases[copy]
            increment = 1 + tree[node]
            parent = node
            while parent:
                tree[parent] += increment
                parent //= 2
            remaining[copy] -= 1
            loads[copy, color] += 1
        assert potential() <= before
        coloring.append(color)
    assert all(0 <= vertex < vertices and 2 ** count <= initial
               for ((vertex, _), _), count in loads.items())
    return tuple(coloring), max(loads.values(), default=0)


def laplace(groups, weights, size):
    result = [[0] * size for _ in range(size)]
    for edges, weight in zip(groups, weights, strict=True):
        for u, v in edges:
            result[u][u] += weight
            result[v][v] += weight
            result[u][v] -= weight
            result[v][u] -= weight
    return result


def linear(left, right, a=1, b=1):
    return [[a * x + b * y for x, y in zip(row, other, strict=True)]
            for row, other in zip(left, right, strict=True)]


def multiply(left, right):
    columns = tuple(zip(*right))
    return [[sum(x * y for x, y in zip(row, col, strict=True)) for col in columns]
            for row in left]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def norm(matrix):
    return max(sum(map(abs, row)) for row in matrix)


def inverse_sqrt(matrix):
    """Small floating-point reference for the constant-spectrum polynomial."""
    unit = identity(len(matrix))
    factor = linear(unit, unit, 0, 1 / sqrt(norm(matrix)))
    for _ in range(13):
        residual = linear(unit, multiply(matrix, multiply(factor, factor)), 3, -1)
        factor = multiply(factor, linear(residual, unit, .5, 0))
    assert norm(linear(multiply(factor, multiply(matrix, factor)), unit, 1, -1)) < 1e-8
    return factor


def exponential(matrix):
    unit = identity(len(matrix))
    squaring = max(0, ceil(norm(matrix)).bit_length())
    base = linear(matrix, unit, 2.0 ** -squaring, 0)
    power = result = unit
    for i in range(1, 23):
        power = linear(multiply(base, power), unit, 1 / i, 0)
        result = linear(result, power)
    for _ in range(squaring):
        result = multiply(result, result)
    return result


def semidefinite(matrix):
    """Exact Schur complement check for the finite output."""
    data = [[F(x) for x in row] for row in matrix]
    for i, row in enumerate(data):
        pivot = row[i]
        if pivot < 0:
            return False
        if pivot == 0:
            if any(row[i + 1:]):
                return False
            continue
        for j in range(i + 1, len(data)):
            for k in range(i + 1, len(data)):
                data[j][k] -= row[j] * row[k] / pivot
    return True


def grouped_selection(groups, weights, size, steps, tolerance):
    """Apply the selector to group colors, then validate its exact output."""
    average = max(1, ceil(F(len(groups), size)))
    colors = 1 << (average - 1).bit_length()
    color, max_load = color_groups(groups, size, colors)
    if colors == 1:
        return weights, max_load, colors
    degree = Counter(i for e in groups for i in {v for edge in e for v in edge})
    diagonal = [degree[i] + colors for i in range(size)]
    unit = identity(size)
    total = laplace(groups, weights, size)
    dr = [1 / sqrt(x) for x in diagonal]

    def normalized(matrix):
        return [[v * dr[i] * dr[j] for j, v in enumerate(row)] for i, row in enumerate(matrix)]

    normal = normalized(total)
    whitener = inverse_sqrt(linear(unit, normal))
    colored_rows = [[index for index, c in enumerate(color) if c == j] for j in range(colors)]
    candidates = []
    for rows in colored_rows:
        sub = laplace([groups[i] for i in rows], [weights[i] for i in rows], size)
        base = linear(unit, normalized(sub), 1, colors)
        candidates.append(multiply(whitener, multiply(base, whitener)))
    mean = [[sum(a[i][j] for a in candidates) / colors for j in range(size)]
            for i in range(size)]
    assert norm(linear(mean, unit, 1, -1)) < 1e-8
    upper = max(1, max(norm(a) for a in candidates))
    eps = float(tolerance)
    partial = [[0.0] * size for _ in range(size)]
    chosen = Counter()
    for j in range(1, steps + 1):
        theta_plus, theta_minus = log1p(eps), -log1p(-eps)
        up = exp(-theta_plus * (1 + eps) * steps / upper
                 + (steps - j) * log1p(eps / upper))
        low = exp(theta_minus * (1 - eps) * steps / upper
                  + (steps - j) * log1p(-eps / upper))
        exp_up = exponential(linear(partial, unit, theta_plus, 0))
        exp_low = exponential(linear(partial, unit, -theta_minus, 0))
        score = linear(exp_up, exp_low, up, -low)
        evaluated = normalized(multiply(whitener, multiply(score, whitener)))

        def edge_score(rows):
            return colors * sum(float(weights[i]) * (evaluated[u][u] + evaluated[v][v]
                                - 2 * evaluated[u][v]) for i in rows for u, v in groups[i])

        common_score = sum(whitener[i][j] * whitener[j][k] * score[k][i]
                           for i in range(size) for j in range(size) for k in range(size))
        scores = list(map(edge_score, colored_rows))
        for value, a in zip(scores, candidates, strict=True):
            direct = sum(score[i][j] * a[j][i] for i in range(size) for j in range(size))
            assert abs(value + common_score - direct) < 1e-6
        best = min(range(colors), key=scores.__getitem__)
        chosen[best] += 1
        partial = linear(partial, candidates[best], 1, 1 / upper)
    extended = linear(total, [[d if i == j else 0 for j in range(size)]
                              for i, d in enumerate(diagonal)])
    sparse = [w * F(colors * chosen[c], steps) for w, c in zip(weights, color, strict=True)]
    difference = linear(laplace(groups, sparse, size), total, 1, -1)
    assert semidefinite(linear(extended, difference, tolerance, 1))
    assert semidefinite(linear(extended, difference, tolerance, -1))
    return sparse, max_load, colors


def graph_for_menus(menus):
    """Make one bundled graph edge list per menu using explicit finite cut bands."""
    boundaries = defaultdict(set)
    profiles = []
    for side, bids in menus:
        slots = (-1, *(i for i, _ in bids))
        intercepts = (0, *(b for _, b in bids))
        directions = {}
        for u, v in combinations(range(len(slots)), 2):
            name = (side, slots[u], slots[v])
            value = intercepts[v] - intercepts[u]
            # The even lattice gives both singletons and short non-singleton bands.
            lo = 4 * (value // 4)
            band = (lo, lo + (1 if value == lo else 4), value)
            if band[1] - band[0] > 1:
                band = (lo + 1, lo + 4, value)
            boundaries[name].update(band[:2])
            directions[u, v] = (name, band)
        profiles.append((side, slots, directions))

    edge_lists, query = [], {}
    for side, slots, directions in profiles:
        edges = [('mass-left', 'mass-right')]
        for (u, v), (name, (lo, hi, _)) in directions.items():
            edges.append(('bands-source', ('band', name, lo, hi)))
        for r in range(1, len(slots)):
            neighbors = [t for t in range(1, len(slots)) if t != r]
            half = len(neighbors) // 2
            ends = []
            for group, competitors in enumerate(([0, *neighbors[:half]], neighbors[half:])):
                descriptor = []
                for t in competitors:
                    pair = min(r, t), max(r, t)
                    name, band = directions[pair]
                    descriptor.append((t, slots[t], name, band[:2]))
                vertex = ('ordinary', side, slots[r], r, group, tuple(descriptor))
                query[vertex] = side, r, slots[r], tuple(descriptor)
                ends.append(vertex)
            edges.append(tuple(ends))
        edge_lists.append(edges)
    for _, _, directions in profiles:
        for name, (lo, hi, _) in directions.values():
            assert not any(lo < v < hi for v in boundaries[name])
    return edge_lists, query


def short_values(query, price, reply):
    def threshold(key):
        side, u, v = key
        return side * (price[v] - (0 if u == -1 else price[u]))

    bits = {}
    for vertex, (side, r, item, comparisons) in query.items():
        this_score = (-side * reply[item], -r)
        victory = True
        for t, other, name, (lo, hi) in comparisons:
            target = threshold(name)
            difference = -1 if hi <= target else int(lo > target)
            if t > r:
                difference *= -1
            other_score = (0 if t == 0 else -side * reply[other], -t)
            victory = victory and (difference > 0 or difference == 0 and this_score > other_score)
        bits[vertex] = victory
    return bits, threshold


def profit_from_edges(edges, bits, threshold, reply):
    profit, uncertain = 0, 0
    for u, v in edges:
        if u == 'bands-source':
            _, name, lo, hi = v
            uncertain += hi - lo > 1 and lo <= threshold(name) < hi
        elif u in bits and bits[u] and bits[v]:
            profit += u[1] * reply[u[2]]
    return profit, uncertain


def check_stars(rng):
    stats = Counter()
    for case in range(32):
        arity = 4 + case % 4
        goods = 2 + case % 3
        scale = 1 << (512 if case % 2 else 5)
        menus = [(rng.choice((-1, 1)), tuple((rng.randrange(goods),
                  scale * rng.randrange(-1, 2) + rng.randrange(-2, 4)) for _ in range(arity)))
                 for _ in range(7)]
        edges, query = graph_for_menus(menus)
        for _ in range(6):
            price = tuple(scale * rng.randrange(-1, 2) + rng.randrange(-2, 4) for _ in range(goods))
            for reply in product((-1, 1), repeat=goods):
                bits, threshold = short_values(query, price, reply)
                for row, (side, bids) in zip(edges, menus, strict=True):
                    profit, uncertain = profit_from_edges(row, bits, threshold, reply)
                    actual = menu_gain(side, bids, price, reply)
                    assert abs(profit) <= 1 and abs(profit - actual) <= 2 * bool(uncertain)
                    stats['menu_checks'] += 1
                    stats['crossed_bands'] += uncertain > 0
        stats['markets'] += 1
    assert stats['crossed_bands']
    return dict(stats)


def check_selection(rng):
    stats = Counter()
    for case in range(5):
        # Edges in separate components stay attached to the same input weight.
        groups = [((rng.randrange(3), 3 + rng.randrange(2)), (5, 6 + rng.randrange(3)))
                  for _ in range(360 + case * 17)]
        weights = [F(rng.randrange(16, 32), 16) for _ in groups]
        sparse, load, colors = grouped_selection(groups, weights, 9, 13, F(2, 5))
        assert 0 < sum(w > 0 for w in sparse) < len(groups)
        for picked in product((0, 1), repeat=9):
            old = sum(w * sum(picked[u] != picked[v] for u, v in e)
                      for w, e in zip(weights, groups, strict=True))
            new = sum(w * sum(picked[u] != picked[v] for u, v in e)
                      for w, e in zip(sparse, groups, strict=True))
            expect = F(2, 5) * (old + sum(picked) * colors + sum(
                len({v for a in group for v in a if picked[v]}) for group in groups))
            assert abs(new - old) <= expect
            stats['cuts'] += 1
        stats['instances'] += 1
        stats['input_menus'] += len(groups)
        stats['selected_menus'] += sum(w > 0 for w in sparse)
        stats['peak_load'] = max(stats['peak_load'], load)
    return dict(stats)


def check_actual_labels():
    stats = Counter()
    # Keep the finite market small and use exact winners to audit the price.
    menus = ((1, ((0, 2),)), (1, ((1, 2),)), (-1, ((0, -2),)), (-1, ((1, -2),)))
    edges, query = graph_for_menus(menus)
    ids = {v: i for i, v in enumerate(dict.fromkeys(v for row in edges for e in row for v in e))}
    copies = 105
    reference = [tuple((ids[u], ids[v]) for u, v in row) for row in edges for _ in range(copies)]
    reduced, _, _ = grouped_selection(reference, [F(1) for _ in reference],
                                      len(ids), 10, F(2, 5))
    for side in (-1, 1):
        model = ray(side, 3, 4)
        model.zero()
        amounts = [sum(reduced[i:i+copies]) for i in range(0, len(reference), copies)]
        for _ in range(4):
            selected = [(h, w, bids) for (h, bids), w in zip(menus, amounts, strict=True)]
            price, _ = circulation_price(selected, 2)
            actual = model.quote(price).labels
            full = [(h, winner_set(h, bids, price), copies) for h, bids in menus]
            assert feedback_cut(full, 2)[0] <= 0
            for row, (h, bids) in zip(edges, menus, strict=True):
                bits, thresh = short_values(query, price, actual)
                assert profit_from_edges(row, bits, thresh, actual)[0] == menu_gain(h, bids, price, actual)
            stats['real_labels'] += 1
        stats['cold_restarts'] += len(model.failures)
    assert stats['cold_restarts'] == 2
    stats['selected_menus'] = sum(w > 0 for w in reduced)
    return dict(stats)


def checks():
    rng = Random(28143)
    return {'star_products': check_stars(rng), 'grouped_selection': check_selection(rng),
            'actual_LP': check_actual_labels()}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True, indent=2))
