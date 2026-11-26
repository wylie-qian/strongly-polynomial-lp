"""Independently check tight cells and the three-dimensional section argument.

The online implementation maintains integer difference matrices while the audit
groups the complete small lattice by its ten B+ block indices. For each truly
crossed cell, two exact integral potentials give a rational chamber witness on
the trial hyperplane. No perturbations or floating-point decisions are used.
"""

from bisect import bisect_right
from collections import Counter
from itertools import product
from math import comb
from random import Random

from check_history_index import DIRECTIONS, HistoryIndex


def boundaries(axis, level):
    if axis.root.level < level:
        return []
    nodes = [axis.root]
    while nodes[0].level > level:
        nodes = [child for node in nodes for child in node.children]
    return [node.low - 1 for node in nodes[1:]]


def chamber(differences, cuts):
    # Integer coordinates compare to half-integer boundaries at t + 1/2.
    return tuple(bisect_right(axis, x - 1) for axis, x in zip(cuts, differences))


def expected_hulls(differences, cuts):
    groups = {}
    for point in differences:
        key = chamber(point, cuts)
        if key not in groups:
            groups[key] = (list(point), list(point))
        else:
            lower, upper = groups[key]
            for k, x in enumerate(point):
                lower[k] = min(lower[k], x)
                upper[k] = max(upper[k], x)
    return {tuple(zip(lower, upper)) for lower, upper in groups.values()}


def cells_by_level(index):
    nodes = [index.root]
    for height in range(index.height, -1, -1):
        yield height, nodes
        nodes = [child for node in nodes for child in node.children]
    assert not nodes


def section_witness(bounds, cut, axes):
    i, j, k = cut
    lo, hi = -bounds[j][i], bounds[i][j]
    if not lo <= k < hi:
        return None
    minimum = [row[i] - bounds[0][i] for row in bounds]
    maximum = [row[j] - bounds[0][j] for row in bounds]
    denom = 2 * (hi - lo)
    numer = 2 * k + 1 - 2 * lo
    point = [x * (denom - numer) + y * numer for x, y in zip(minimum, maximum)]
    assert 2 * (point[i] - point[j]) == (2 * k + 1) * denom
    signs = []
    for (u, v), thresholds in zip(DIRECTIONS, axes):
        value = 2 * (point[u] - point[v])
        sides = [value - (2 * t + 1) * denom for t in thresholds]
        assert all(d != 0 for d in sides)
        signs.append(sum(d > 0 for d in sides))
    return tuple(signs)


def run(pivot):
    radius = 2
    bound = 2 * radius if pivot else radius
    points = [(0, *x) for x in product(range(-bound, bound + 1), repeat=4)]
    differences = [tuple(x[i] - x[j] for i, j in DIRECTIONS) for x in points
                   if not pivot or max(x) - min(x) <= 2 * radius]
    index = HistoryIndex(radius, pivot)
    schedule = [(i, j, t) for i, j in DIRECTIONS for t in range(-5, 6)]
    rng = Random(1741 + int(pivot))
    rng.shuffle(schedule)
    stats = Counter()
    for n, cut in enumerate(schedule):
        if n % 9 == 0 or n + 1 == len(schedule):
            for level, nodes in cells_by_level(index):
                cuts = [boundaries(index.directions[axis], level) for axis in DIRECTIONS]
                matrices = [node.bounds for node in nodes]
                actual = {tuple((-b[j][i], b[i][j]) for i, j in DIRECTIONS) for b in matrices}
                assert len(actual) == len(nodes)
                assert actual == expected_hulls(differences, cuts)
                stats['tight cells'] += len(actual)
                stats['levels'] += 1
                for query in (cut, (*DIRECTIONS[n % len(DIRECTIONS)], 0)):
                    seen = set()
                    for b in matrices:
                        witness = section_witness(b, query, cuts)
                        if witness is not None:
                            assert witness not in seen
                            seen.add(witness)
                    h = sum(map(len, cuts))
                    assert len(seen) <= sum(comb(h, s) for s in range(min(3, h) + 1))
                    stats['distinct section witnesses'] += len(seen)
                    stats['sections'] += 1
        index.insert(cut)
    assert index.height >= 3 and stats['distinct section witnesses'] > 40
    return dict(sorted(stats.items()))


if __name__ == '__main__':
    for use_pivot in (False, True):
        print('pivot' if use_pivot else 'box', run(use_pivot))
