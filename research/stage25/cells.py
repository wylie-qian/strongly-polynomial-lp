"""Enumerate physically attainable market cells and check their full frozen cash."""

from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path
from random import Random
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage23.dyadic import Prior, packet_quantiles


def bound_difference(matrix, i, j, value):
    """Impose x_i - x_j <= value on a closed matrix of integer bounds."""
    if matrix[i][j] <= value:
        return matrix
    if matrix[j][i] < -value:
        return None
    return tuple(tuple(min(old, row[i] + value + tail)
                       for old, tail in zip(row, matrix[j], strict=True))
                 for row in matrix)


def enumerate_cells(matrix, directions, edges):
    """Edges are sorted half-open integer endpoints on each direction."""
    def visit(d, bounds, key):
        if d == len(directions):
            yield key, tuple(row[0] for row in bounds)
            return
        i, j = directions[d]
        starts = edges[d]
        first = bisect_right(starts, -bounds[j][i]) - 1
        last = bisect_right(starts, bounds[i][j]) - 1
        for bucket in range(first, last + 1):
            low, high = starts[bucket:bucket+2]
            clipped = bound_difference(bounds, i, j, high-1)
            clipped = bound_difference(clipped, j, i, -low)
            assert clipped is not None
            yield from visit(d+1, clipped, key+(bucket,))
    return dict(visit(0, matrix, ()))


def features(point, directions):
    return tuple(point[i]-point[j] for i, j in directions)


def locate(value, edges):
    return tuple(bisect_right(row, v)-1 for v, row in zip(value, edges, strict=True))


def cash_and_quantiles(cells, coefficients, edges, prior, offset, buckets):
    lengths = [[prior.cdf(end+offset) - prior.cdf(start+offset)
                for start, end in zip(row[:-1], row[1:], strict=True)] for row in edges]
    total = F(0)
    marginals = [[] for _ in edges]
    for key in cells:
        weights = [lengths[i][b] for i, b in enumerate(key)]
        cash = coefficients[key] * prod(weights)
        total += cash
        for i, b in enumerate(key):
            lo, hi = edges[i][b:b+2]
            marginals[i].append((lo+offset, hi+offset, cash/weights[i]))
    return total, [packet_quantiles(prior, rows, buckets) for rows in marginals]


def check_seven_slot_cells():
    k = 7
    directions = [(i, j) for j, i in combinations(range(k+1), 2)]
    # Some directions isolate equality, others keep larger bins.
    edges = [(-3, -1, 0, 1, 2, 3) if i % 3 == 0 else (-3, 0, 1, 3)
             for i in range(len(directions))]
    count = 0
    for anchored in (False, True):
        base = tuple(tuple(0 if i == j else 1 if not anchored and 0 in (i, j) else 2
                           for j in range(k+1)) for i in range(k+1))
        # Two occurrences share the same underlying coordinate in this group.
        base = bound_difference(bound_difference(base, 5, 2, 0), 2, 5, 0)
        physical = set()
        for a, b, c, d, e, f in product((-1, 0, 1), repeat=6):
            for anchor in ((-1, 0, 1) if anchored else (0,)):
                physical.add((0, *(v-anchor for v in (a, b, c, d, b, e, f))))
        cells = enumerate_cells(base, directions, edges)
        assert cells.keys() == {locate(features(x, directions), edges) for x in physical}
        assert all(x in physical and locate(features(x, directions), edges) == key
                   for key, x in cells.items())
        count += len(cells)
    return count


def check():
    rng = Random(1877)
    stats = Counter()
    radius = 2
    offset = 4
    for k, pivot in product((2, 3, 4), (False, True)):
        # x_i is an absolute guess or its difference from a common pivot.
        directions = [(i, j) for j, i in combinations(range(k+1), 2)]
        matrix = tuple(tuple(0 if i == j else
                             radius if not pivot and 0 in (i, j) else 2*radius
                             for j in range(k+1)) for i in range(k+1))
        corners = list(product(range(-radius, radius+1), repeat=k))
        physical = {(0, *(v-u for v in c)) for c in corners
                    for u in (range(-radius, radius+1) if pivot else (0,))}
        for trial in range(7):
            prior = Prior(4)
            for value in rng.sample(range(16), 4):
                prior = prior.mark(value)
            coarse = [sorted({-offset, 16-offset, *rng.sample(range(-3, 5), 2)})
                      for _ in directions]
            fine = [sorted({*row, *rng.sample(range(-3, 5), 3)}) for row in coarse]
            old = enumerate_cells(matrix, directions, coarse)
            new = enumerate_cells(matrix, directions, fine)
            for partition, cells in ((coarse, old), (fine, new)):
                genuine = {locate(features(p, directions), partition) for p in physical}
                assert set(cells) == genuine
                assert all(p in physical and locate(features(p, directions), partition) == key
                           for key, p in cells.items())
                stats["witnessed_cells"] += len(cells)
            factors = {key: F(rng.randrange(1, 21), 8) for key in old}
            inherited = {key: factors[locate(features(p, directions), coarse)]
                         for key, p in new.items()}
            old_cash, _ = cash_and_quantiles(old, factors, coarse, prior, offset, 4)
            new_cash, cuts = cash_and_quantiles(new, inherited, fine, prior, offset, 4)
            assert 0 < new_cash <= old_cash
            stats["strict_phantom_losses"] += new_cash < old_cash
            stats["refinements"] += 1
            if k != 2:
                continue
            # Independent model: charge every latent product point in a retained
            # box, even when that particular point has no physical realization.
            masses = [prior.cdf(x+1)-prior.cdf(x) for x in range(16)]
            marginals = [Counter() for _ in directions]
            enumerated = F(0)
            for v in product(range(16), repeat=len(directions)):
                key = locate(tuple(x-offset for x in v), fine)
                if key not in new:
                    continue
                cash = inherited[key]*prod(masses[x] for x in v)
                enumerated += cash
                for i, value in enumerate(v):
                    marginals[i][value] += cash
            assert enumerated == new_cash
            for margins, computed in zip(marginals, cuts, strict=True):
                targets = [j*enumerated/4 for j in range(1, 5)]
                reference = {min(x for x in margins if sum(margins[y] for y in margins if y<=x)>=t)
                             for t in targets}
                assert sorted(reference) == computed
                stats["dense_marginal_checks"] += 1
    assert stats["strict_phantom_losses"] and stats["dense_marginal_checks"] == 42
    stats["seven_slot_tied_cells"] = check_seven_slot_cells()
    return dict(stats)


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True))
