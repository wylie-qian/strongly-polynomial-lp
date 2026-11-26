"""Compress cactus-supported matrices and independently test minor and LP basis signs.

Run python3 research/stage15/check_cactus.py. All matrix arithmetic is exact.
"""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations
from math import prod
from random import Random


class OverlappingCycles(ValueError):
    """Two fundamental cycles use the same tree edge."""


def support_forest(matrix):
    """Return BFS parents, depths, positive row/column factors and non-tree edges."""
    m, n = len(matrix), len(matrix[0])
    if n == 0 or any(len(row) != n for row in matrix):
        raise ValueError("expected a nonempty rectangular matrix")
    neighbors = [[] for _ in range(m + n)]
    for i, row in enumerate(matrix):
        for j, a in enumerate(row):
            if a:
                neighbors[i].append((m + j, a))
                neighbors[m + j].append((i, a))
    parent = [-1] * (m + n)
    depth = [0] * (m + n)
    factor = [F(1)] * (m + n)
    for root in range(m + n):
        if parent[root] != -1:
            continue
        parent[root] = root
        pending = deque([root])
        while pending:
            u = pending.popleft()
            for v, a in neighbors[u]:
                if parent[v] == -1:
                    parent[v] = u
                    depth[v] = depth[u] + 1
                    factor[v] = F(1) / (factor[u] * abs(a))
                    pending.append(v)
    chords = [(i, v) for i in range(m) for v, _ in neighbors[i]
              if parent[i] != v and parent[v] != i]
    return parent, depth, factor, chords


def require_disjoint_cycles(parent, depth, chords):
    """Mark a tree edge by its child while tracing each chord's fundamental cycle."""
    used = set()
    for u, v in chords:
        while u != v:
            if depth[u] < depth[v]:
                u, v = v, u
            if u in used:
                raise OverlappingCycles("two cycles share a support edge")
            used.add(u)
            u = parent[u]


def sign(x):
    return (x > 0) - (x < 0)


def short_representative(matrix, factor):
    m = len(matrix)
    return [[sign(a) * F(2) ** sign(abs(a) * factor[i] * factor[m + j] - 1)
             for j, a in enumerate(row)] for i, row in enumerate(matrix)]


def compress_cactus(matrix):
    parent, depth, factor, chords = support_forest(matrix)
    require_disjoint_cycles(parent, depth, chords)
    return short_representative(matrix, factor)


def cactus_by_path_count(matrix):
    """Independent small-graph oracle. Each edge may have at most one detour."""
    m, n = len(matrix), len(matrix[0])
    graph = [set() for _ in range(m + n)]
    for i, row in enumerate(matrix):
        for j, a in enumerate(row):
            if a:
                graph[i].add(m + j)
                graph[m + j].add(i)
    for start in range(m):
        for end in graph[start]:
            pending = [(start, {start})]
            paths = 0
            while pending:
                u, visited = pending.pop()
                for v in graph[u] - visited:
                    if u == start and v == end:
                        continue
                    if v == end:
                        paths += 1
                        if paths == 2:
                            return False
                    else:
                        pending.append((v, visited | {v}))
    return True


def determinant(matrix):
    """Fractional elimination with row swaps, independent of matching or cycle data."""
    work = [list(map(F, row)) for row in matrix]
    result = F(1)
    for j in range(len(work)):
        pivot = next((i for i in range(j, len(work)) if work[i][j]), None)
        if pivot is None:
            return F(0)
        if pivot != j:
            work[j], work[pivot] = work[pivot], work[j]
            result = -result
        result *= work[j][j]
        for i in range(j + 1, len(work)):
            if work[i][j]:
                ratio = work[i][j] / work[j][j]
                for k in range(j + 1, len(work)):
                    work[i][k] -= ratio * work[j][k]
    return result


def check_minors(matrix, compressed, counts):
    m, n = len(matrix), len(matrix[0])
    for k in range(1, min(m, n) + 1):
        for rows in combinations(range(m), k):
            for cols in combinations(range(n), k):
                left, right = (determinant([[a[i][j] for j in cols] for i in rows])
                               for a in (matrix, compressed))
                assert sign(left) == sign(right), (rows, cols, left, right)
                counts["minor signs"] += 1
    counts["matrices with all minors checked"] += 1


def independent_rows(rows):
    echelon, selected = {}, []
    for i, raw in enumerate(rows):
        row = list(map(F, raw))
        for pivot in sorted(echelon):
            if row[pivot]:
                row = [x - row[pivot] * q for x, q in zip(row, echelon[pivot])]
        pivot = next((j for j, x in enumerate(row) if x), None)
        if pivot is not None:
            echelon[pivot] = [x / row[pivot] for x in row]
            selected.append(i)
    return selected


def basis_tableau(rows, basis):
    """Return B^{-1}[A b] by Gauss-Jordan elimination on the selected rows."""
    work = [list(map(F, row)) for row in rows]
    for k, col in enumerate(basis):
        pivot = next((i for i in range(k, len(work)) if work[i][col]), None)
        if pivot is None:
            return None
        work[pivot], work[k] = work[k], work[pivot]
        work[k] = [x / work[k][col] for x in work[k]]
        for i, row in enumerate(work):
            if i != k and row[col]:
                work[i] = [x - row[col] * h for x, h in zip(row, work[k])]
    return work


def lp_profiles(matrix):
    """Exact basic-value, tableau and reduced-cost signs for min{cx : Ax=b, x≥0}."""
    constraints, costs = matrix[:-1], matrix[-1][:-1]
    selected = independent_rows([row[:-1] for row in constraints])
    if len(independent_rows(constraints)) > len(selected):
        return selected, "infeasible", {}
    profiles, optimal, feasible, ray = {}, False, False, False
    for basis in combinations(range(len(costs)), len(selected)):
        tab = basis_tableau([constraints[i] for i in selected], basis)
        if tab is None:
            continue
        xb = [row[-1] for row in tab]
        rc = [c - sum(costs[col] * row[j] for col, row in zip(basis, tab))
              for j, c in enumerate(costs)]
        value = sum(costs[col] * t for col, t in zip(basis, xb))
        profiles[basis] = ([list(map(sign, row)) for row in tab], list(map(sign, rc)), sign(value))
        if all(x >= 0 for x in xb):
            assert all(sum(row[col] * t for col, t in zip(basis, xb)) == row[-1]
                       for row in constraints)
            feasible = True
            optimal |= all(d >= 0 for d in rc)
            for j, d in enumerate(rc):
                if d < 0 and all(row[j] <= 0 for row in tab):
                    # The nonbasic component is 1, the basic components are -B^{-1}A_j.
                    assert all(row[j] == sum(row[col] * t[j] for col, t in zip(basis, tab))
                               for row in constraints)
                    ray = True
    assert not (optimal and ray)
    assert not feasible or optimal or ray
    return selected, ("optimal" if optimal else "unbounded" if ray else "infeasible"), profiles


def check_lp(matrix, compressed, counts, expected=None):
    assert matrix[-1][-1] == 0
    left, right = lp_profiles(matrix), lp_profiles(compressed)
    assert left == right
    if expected:
        assert left[1] == expected
    counts["LP " + left[1]] += 1
    counts["nonsingular LP bases"] += len(left[2])


def masked_matrix(m, n, mask, rng, palette):
    return [[rng.choice(palette) if mask & (1 << (i * n + j)) else F(0)
             for j in range(n)] for i in range(m)]


def bridged_squares(k):
    matrix = [[F(0)] * (2 * k) for _ in range(2 * k)]
    ratios = [F(7, 5), F(1, 3), F(-5), F(1) + F(1, 2**250)]
    for p in range(k):
        i = 2 * p
        matrix[i][i:i + 2] = [F(1), F(1)]
        matrix[i + 1][i:i + 2] = [F(1), ratios[p % len(ratios)]]
        if p + 1 < k:
            matrix[i + 1][i + 2] = F(-17, 31)
    return matrix


def petals(k):
    """Distinct 4-cycles sharing exactly the central row."""
    matrix = [[F(0)] * (2 * k) for _ in range(k + 1)]
    for p in range(k):
        matrix[0][2 * p:2 * p + 2] = [F(2 ** (p + 2)), F(-3, 5)]
        # The first cycle has an exact zero determinant.
        matrix[p + 1][2 * p:2 * p + 2] = [F(2 ** (p + 3)), F(p - 6, 5)]
    return matrix


def main():
    rng, counts = Random(1501), Counter()
    small = [F(-3), F(-1), F(-1, 2), F(1, 3), F(1), F(3, 2), F(7)]
    for m, n, bits, is_lp in [(3, 3, 9, False), (3, 4, 11, True)]:
        for mask in range(2**bits):
            matrix = masked_matrix(m, n, mask, rng, small)
            is_cactus = cactus_by_path_count(matrix)
            try:
                compressed = compress_cactus(matrix)
            except OverlappingCycles:
                assert not is_cactus
                counts["rejected supports"] += 1
                continue
            assert is_cactus
            counts["accepted enumerated supports"] += 1
            check_minors(matrix, compressed, counts)
            if is_lp:
                check_lp(matrix, compressed, counts)

    eps = F(1, 2**512)
    named = [
        ([[1, 1, 1], [-1, -1, 0]], "optimal"),            # alternative optima
        ([[1, 0, 0], [0, 0, 0]], "optimal"),              # degenerate basic value
        ([[1, 0, 1], [0, -1, 0]], "unbounded"),
        ([[1, 1, -1], [0, 0, 0]], "infeasible"),
        ([[1, 0, 1], [2, 0, 3], [1, 1, 0]], "infeasible"),
        ([[1, 0, 1], [2, 0, 2], [3, 0, 0]], "optimal"),
    ]
    for matrix, expected in named:
        compressed = compress_cactus(matrix)
        check_minors(matrix, compressed, counts)
        check_lp(matrix, compressed, counts, expected)

    for matrix in [petals(k) for k in (1, 2, 3, 4)] + [bridged_squares(k) for k in (2, 3)]:
        # Positive gauges make entries vary by over 1000 binary orders of magnitude.
        matrix = [[a * F(2) ** (520 * (i % 3 - 1) + 240 * (j % 3 - 1) + 17 * i - j)
                   for j, a in enumerate(row)] for i, row in enumerate(matrix)]
        check_minors(matrix, compress_cactus(matrix), counts)
    for delta in [-eps, F(0), eps]:
        matrix = [[1, 1], [1, 1 + delta]]
        check_minors(matrix, compress_cactus(matrix), counts)
        assert sign(determinant(compress_cactus(matrix))) == sign(delta)
    for k in (4, 8, 16, 32):
        matrix = bridged_squares(k)
        exact = prod(matrix[2 * p + 1][2 * p + 1] - 1 for p in range(k))
        assert determinant(matrix) == exact
        assert sign(determinant(compress_cactus(matrix))) == sign(exact)
        counts["large chain determinants"] += 1

    # On K_{2,3}, independently rounding the two chords erases their relative order.
    matrix = [[1, 1, 1], [1, 2, 3]]
    assert not cactus_by_path_count(matrix)
    parent, depth, factor, chords = support_forest(matrix)
    try:
        require_disjoint_cycles(parent, depth, chords)
    except OverlappingCycles:
        pass
    else:
        raise AssertionError("expected overlapping cycles")
    unchecked = short_representative(matrix, factor)
    assert determinant([row[1:] for row in matrix]) == 1
    assert determinant([row[1:] for row in unchecked]) == 0
    for label in sorted(counts):
        print(f"{label}: {counts[label]}")
    print("overlap control: K_{2,3} minor +1 becomes 0 under unchecked rounding")


if __name__ == "__main__":
    main()
