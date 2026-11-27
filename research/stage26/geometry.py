"""Check exact positive reductions against original spaces and cold calibration."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / 'research/stage16')]
from research.stage15.block_intervals import dot
from research.stage15.check_cactus import basis_tableau, determinant, independent_rows
from research.stage16.check_lp import kernel
from research.stage19.certificate_histories import make_chart, Restart
from research.stage22.reachable import maximum_support
from research.stage24.cold import ExchangeCalibration


def multiply(left, right):
    columns = list(zip(*right))
    return [[dot(row, column) for column in columns] for row in left]


def orthogonal_projection(rows, weights):
    """Project onto the given row space in the diagonal weighted inner product."""
    n = len(weights)
    if not rows:
        return [[F(0)] * n for _ in range(n)]
    weighted = [[a * w for a, w in zip(row, weights, strict=True)] for row in rows]
    gram = multiply(weighted, list(zip(*rows)))
    system = [g + b for g, b in zip(gram, weighted, strict=True)]
    solved = basis_tableau(system, list(range(len(rows))))
    return multiply(list(zip(*rows)), [row[len(rows):] for row in solved])


def partition_factors(rows, left, right, seed):
    """Return the coarsest refinement for these positive weights and seed."""
    n = len(left)
    assert len(right) == len(seed) == n and min(left) > 0 and min(right) > 0
    weights = [v / u for u, v in zip(left, right, strict=True)]
    projector = orthogonal_projection(rows, weights)
    scaled = [[a * left[j] / left[i] for j, a in enumerate(row)]
              for i, row in enumerate(projector)]
    blocks = [[i for i, label in enumerate(seed) if label == key]
              for key in sorted(set(seed))]
    while True:
        signatures = [tuple(sum(row[j] for j in block) for block in blocks)
                      for row in scaled]
        refined = []
        for block in blocks:
            parts = []
            for i in sorted(block, key=signatures.__getitem__):
                if not parts or signatures[i] != signatures[parts[-1][0]]:
                    parts.append([])
                parts[-1].append(i)
            refined.extend(parts)
        if len(refined) == len(blocks):
            break
        blocks = refined
    block_id = {i: b for b, block in enumerate(blocks) for i in block}
    gram = [sum(left[i] * right[i] for i in block) for block in blocks]
    u = [[left[i] if block_id[i] == b else F(0) for b in range(len(blocks))]
         for i in range(n)]
    v = [[right[i] / gram[b] if block_id[i] == b else F(0) for b in range(len(blocks))]
         for i in range(n)]
    assert multiply(list(zip(*v)), u) == [
        [int(i == j) for j in range(len(blocks))] for i in range(len(blocks))]
    return blocks, u, v


def quotient(positive, negative, u, v):
    """Check UVᵀ C ⊆ C and return bases of Vᵀ C and its orthogonal complement."""
    assert len(u) == len(v) and min(min(row) for row in (*u, *v)) >= 0
    k = len(u[0])
    assert all(len(row) == k for row in (*u, *v))
    if positive and negative:
        cross = multiply(multiply(negative, u), list(zip(*multiply(positive, v))))
        if any(any(row) for row in cross):
            return None
    projected = multiply(positive, v)
    basis = [projected[i] for i in independent_rows(projected)]
    return basis, kernel(basis, k)


def lift_witnesses(positive, negative, u, v, reduced):
    k = len(u[0])
    x_small, y_small = [maximum_support(rows, k) for rows in reduced]
    x = tuple(dot(row, x_small) for row in u)
    y = tuple(dot(row, y_small) for row in v)
    assert min(x) >= 0 and min(y) >= 0
    assert all(dot(x, row) == 0 for row in negative)
    assert all(dot(y, row) == 0 for row in positive)
    assert all(a * b == 0 for a, b in zip(x, y, strict=True))
    return x, y


def signs(x, y):
    return tuple((a > 0) - (b > 0) for a, b in zip(x, y, strict=True))


def check_ordinary_feasibility(g, witnesses):
    """Use the first head coordinate as α and verify Ax <= b or its Farkas ray."""
    r, s = len(g), len(g[0])
    a = [[-int(i == j) for j in range(r - 1)] for i in range(r - 1)]
    a.extend([[-g[i][j] for i in range(1, r)] for j in range(s)])
    b = [F(0)] * (r - 1) + list(g[0])
    x, y = witnesses
    if x[0] > 0:
        primal = [z / x[0] for z in x[1:r]]
        assert all(dot(row, primal) <= rhs for row, rhs in zip(a, b, strict=True))
        return 1
    assert y[0] > 0 and min(y[1:]) >= 0
    assert all(dot(column, y[1:]) == 0 for column in zip(*a))
    assert dot(b, y[1:]) == -y[0] < 0
    return -1


def dense_block_chart(core, size):
    """Circulant signed contrasts plus a cold, initially truncated, block mean."""
    assert size >= 3 and size % 2 == 1
    scale, tail = F(1, 16), F(1, 1 << 80)
    offset_values = [scale] * (size // 2) + [-scale] * (size // 2)
    result = []
    for i in range(size * len(core)):
        a, x = divmod(i, size)
        row = []
        for j in range(size * len(core[0])):
            b, y = divmod(j, size)
            offset = (y - x) % size
            row.append(tail * core[a][b] if offset == size - 1 else offset_values[offset])
        result.append(row)
    return result


def actual_zero_labels(g):
    positive, negative = make_chart(g)
    r, n = len(positive), len(g) + len(g[0])
    oracle = ExchangeCalibration(positive, negative, n)
    zero = (0,) * n
    try:
        table, pivots, _, exchanges = oracle.terminal_chart(zero)
    except Restart:
        table, pivots, _, exchanges = oracle.terminal_chart(zero)
    assert oracle.restarts == 1 and exchanges == 0
    assert len(oracle.successful) == 1
    assert all(k == v for k, v in oracle.proxy_pairs.items())
    expected = tuple(range(r)) + tuple(range(n + r, 2 * n))
    assert pivots == expected
    short = [row[r:n] for row in table[:r]]
    assert short == [[F(0) if abs(entry) < F(1, 16) else entry for entry in row] for row in g]
    short_positive, short_negative = make_chart(short)
    assert [row[:n] for row in table[:r]] == short_positive
    assert [row[n:] for row in table[r:]] == short_negative
    # The all-one coefficient vector witnesses each head. Every tail block
    # has zero total on all rows, so its short-box maximum is below 1/4.
    assert all(sum(column) == 0 for column in zip(*short))
    assert all(sum(row) == 0 for row in short)
    assert (n - r - 1) * oracle.eps < F(1, 4)
    labels = (1,) * r + (-1,) * (n - r)
    return labels, oracle.restarts, oracle.requests


def checked_partition(positive, negative, left, right, seed):
    blocks, u, v = partition_factors(positive, left, right, seed)
    reduced = quotient(positive, negative, u, v)
    assert reduced is not None
    witnesses = lift_witnesses(positive, negative, u, v, reduced)
    assert all(a + b > 0 for a, b in zip(*witnesses, strict=True))
    return blocks, witnesses


def check_dense_cases():
    cases = []
    for core, expected in (([[1]], 1), ([[-1]], -1),
                           ([[1, -1], [-1, 2]], 1), ([[1, -1], [-2, 1]], -1)):
        g = dense_block_chart(core, 3)
        n = len(g) + len(g[0])
        positive, negative = make_chart(g)
        z, restarts, requests = actual_zero_labels(g)
        unit = [F(1)] * n
        blocks, witnesses = checked_partition(positive, negative, unit, unit, z)
        truth = signs(*witnesses)
        assert all(h == expected for h in truth)
        assert check_ordinary_feasibility(g, witnesses) == truth[0]
        assert len(blocks) <= len(core) + len(core[0])
        assert any(a != b for a, b in zip(z, truth, strict=True))
        direct = [maximum_support(rows, n) for rows in (positive, negative)]
        assert signs(*direct) == truth
        cases.append({'n': n, 'quotient': len(blocks), 'zero': z, 'true': truth,
                      'restarts': restarts, 'minor_requests': requests})
    assert cases[0]['zero'] == cases[1]['zero'] and cases[2]['zero'] == cases[3]['zero']
    return cases


def check_random_cases():
    rng = Random(20261128)
    counts = Counter()
    for _ in range(20):
        r, s = rng.randint(1, 2), rng.randint(1, 2)
        size = rng.choice((3, 5, 7))
        core = [[rng.choice((-2, -1, 0, 1, 2)) for _ in range(s)] for _ in range(r)]
        g = dense_block_chart(core, size)
        n = len(g) + len(g[0])
        scale = [F(i + 2, 2 * i + 3) * F(2) ** (i - n // 2) for i in range(n)]
        original = make_chart(g)
        positive = [[a * d for a, d in zip(row, scale)] for row in original[0]]
        negative = [[a / d for a, d in zip(row, scale)] for row in original[1]]
        blocks, result = checked_partition(positive, negative, scale, [1 / d for d in scale],
                                           [1] * len(g) + [-1] * len(g[0]))
        assert len(blocks) <= r + s
        core_g = [[F(x, 1 << 80) for x in row] for row in core]
        reference = [maximum_support(rows, r + s) for rows in make_chart(core_g)]
        assert signs(*result) == tuple(h for h in signs(*reference) for _ in range(size))
        if n <= 9:
            direct = [maximum_support(rows, n) for rows in (positive, negative)]
            assert signs(*direct) == signs(*result)
            counts['direct_small_checks'] += 1
        counts['weighted_cases'] += 1
        counts['weighted_coordinates'] += n
        counts['reduced_coordinates'] += len(blocks)
    return counts


def check_overlapping_templates():
    a = [[F(1 + i), F((i + 2) ** 2)] for i in range(5)]
    b = [[F((i + 1) ** 2 + 1), F(9 - i)] for i in range(5)]
    k_a, k_b = [kernel(list(zip(*m)), len(m)) for m in (a, b)]
    zeros = [F(0)] * 5
    positive = [list(col) + zeros for col in zip(*a)] + [x + y for x, y in zip(k_a, k_b)]
    n = len(a) + len(b)
    negative = kernel(positive, n)
    u = [row + zeros[:2] for row in a] + [zeros[:2] + row for row in b]
    reduced = quotient(positive, negative, u, u)
    expected = (1,) * 5 + (-1,) * 5
    assert reduced is not None and signs(*lift_witnesses(positive, negative, u, u, reduced)) == expected
    unit = [F(1)] * n
    blocks, _, _ = partition_factors(positive, unit, unit, [0] * n)
    assert len(blocks) == n

    partial = [row[:2] for row in u]
    reduced_partial = quotient(positive, negative, partial, partial)
    assert reduced_partial is not None
    partial_result = lift_witnesses(positive, negative, partial, partial, reduced_partial)
    assert signs(*partial_result) == (1,) * 5 + (0,) * 5

    bad_sum = [row + [F(i == 0)] for i, row in enumerate(u)]
    assert quotient(positive, negative, bad_sum, bad_sum) is None
    separate = (kernel(multiply(negative, bad_sum), 5), kernel(multiply(positive, bad_sum), 5))
    assert signs(*lift_witnesses(positive, negative, bad_sum, bad_sum, separate)) == expected
    return {'n': n, 'unweighted_cells': len(blocks), 'factor_columns': len(u[0]),
            'partial_covered': 5, 'separate_templates_cover': n}


def contraction_chart(rows, zeros, active, projected):
    columns = list(zip(*rows))
    order = zeros + active + projected
    pivots = [order[i] for i in independent_rows([columns[j] for j in order])] if rows else []
    chart = basis_tableau(rows, pivots)
    retained = [i for i, pivot in enumerate(pivots) if pivot in active]
    restricted = [[chart[i][j] for j in active] for i in retained]
    return restricted, retained, chart, pivots


def check_contractions():
    rng = Random(71)
    counts = Counter()
    for _ in range(35):
        r, s = rng.randint(1, 4), rng.randint(1, 4)
        n = r + s
        chart = [[F(rng.randint(-3, 3), rng.randint(1, 3)) for _ in range(s)]
                 for _ in range(r)]
        positive, negative = make_chart(chart)
        x, y = [maximum_support(rows, n) for rows in (positive, negative)]
        witnesses = []
        for maximal, other in ((x, negative), (y, positive)):
            allowed = [i for i in range(n) if maximal[i] and rng.randrange(2)]
            equations = [[row[i] for i in allowed] for row in other]
            small = maximum_support(kernel(equations, len(allowed)), len(allowed))
            known = [F(0)] * n
            for i, t in zip(allowed, small, strict=True):
                known[i] = t
            witnesses.append(known)
        known_x, known_y = witnesses
        p = [i for i in range(n) if known_x[i]]
        m = [i for i in range(n) if known_y[i]]
        active = [i for i in range(n) if i not in p and i not in m]
        reduced = []
        for rows, other, eliminated, discarded, known in [(positive, negative, m, p, known_x),
                                                           (negative, positive, p, m, known_y)]:
            part, retained, full, pivots = contraction_chart(rows, eliminated, active, discarded)
            reduced.append(part)
            x0 = maximum_support(part, len(active)) if active else []
            lifted = [sum(x0[active.index(pivots[j])] * full[j][i] for j in retained)
                      for i in range(n)]
            assert all(lifted[i] == 0 for i in eliminated)
            assert [lifted[i] for i in active] == x0
            cap = max([F(0), *(-lifted[i] / known[i] for i in discarded)])
            repaired = [a + cap * b for a, b in zip(lifted, known, strict=True)]
            assert min(repaired) >= 0
            assert all(dot(row, repaired) == 0 for row in other)
            assert [repaired[i] for i in active] == x0
            counts['lift_checks'] += 1
            rank = len(rows)
            denominator = determinant([[row[j] for j in pivots] for row in rows])
            for size in range(len(retained) + 1):
                for selected_rows in combinations(range(len(retained)), size):
                    for selected_cols in combinations(range(len(active)), size):
                        replaced = pivots[:]
                        for a, b in zip(selected_rows, selected_cols, strict=True):
                            replaced[retained[a]] = active[b]
                        minor = determinant([[part[a][b] for b in selected_cols] for a in selected_rows])
                        mother = determinant([[row[j] for j in replaced] for row in rows])
                        assert len(replaced) == rank and minor * denominator == mother
                        counts['mother_minor_checks'] += 1
        assert all(dot(a, b) == 0 for a in reduced[0] for b in reduced[1])
        assert sum(map(len, reduced)) == len(active)
        reduced_supports = [maximum_support(rows, len(active)) if active else [] for rows in reduced]
        assert signs(*reduced_supports) == tuple(signs(x, y)[i] for i in active)
        counts['certified_contractions'] += 1
        counts['removed_coordinates'] += len(p) + len(m)
    return counts


def main():
    counts = {'cold': check_dense_cases(), 'random': check_random_cases(),
              'templates': check_overlapping_templates(), 'contracts': check_contractions()}
    print(json.dumps(counts, ensure_ascii=False))


if __name__ == '__main__':
    main()
