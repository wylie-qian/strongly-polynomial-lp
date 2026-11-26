"""Short representatives for bridges, cycles and numerical-rank-at-most-two blocks.

compress_blocks(matrix) accepts a dense rectangular integer or Fraction matrix.
UnsupportedBlock reports a structural limitation of this compressor.
Run python3 research/stage15/block_compression.py for exact reproducible checks.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

if __package__:
    from .check_cactus import check_lp, check_minors, compress_cactus, determinant, masked_matrix, sign
    from .rank_two import RankAboveTwo, compress_rank_two
else:
    from check_cactus import check_lp, check_minors, compress_cactus, determinant, masked_matrix, sign
    from rank_two import RankAboveTwo, compress_rank_two


class UnsupportedBlock(ValueError):
    """The support contains a biconnected block outside the implemented families."""


def support_blocks(matrix):
    """Tarjan's edge stack with an explicit DFS stack. An isolated vertex has no edge block."""
    m, n = len(matrix), len(matrix[0])
    neighbors = [[] for _ in range(m + n)]
    for i, row in enumerate(matrix):
        for j, a in enumerate(row):
            if a:
                neighbors[i].append(m + j)
                neighbors[m + j].append(i)
    discovery = [-1] * (m + n)
    parent = [-1] * (m + n)
    low = [0] * (m + n)
    edges = []
    time = 0
    for root in range(m + n):
        if discovery[root] != -1:
            continue
        discovery[root] = low[root] = time
        time += 1
        active = [(root, iter(neighbors[root]))]
        while active:
            u, candidates = active[-1]
            v = next(candidates, None)
            if v is None:
                active.pop()
                p = parent[u]
                if p == -1:
                    continue
                low[p] = min(low[p], low[u])
                if low[u] >= discovery[p]:
                    block = []
                    while True:
                        a, b = edges.pop()
                        block.append((min(a, b), max(a, b) - m))
                        if (a, b) == (p, u):
                            break
                    yield block
            elif discovery[v] == -1:
                parent[v] = u
                discovery[v] = low[v] = time
                time += 1
                edges.append((u, v))
                active.append((v, iter(neighbors[v])))
            elif v != parent[u] and discovery[v] < discovery[u]:
                low[u] = min(low[u], discovery[v])
                edges.append((u, v))


def rank_two_rows(first, second):
    """Sort absolute ratios jointly. Equal ratios share an integer rank."""
    ratios = [abs(y / x) for x, y in zip(first, second)]
    ranks = {r: F(k) for k, r in enumerate(sorted(set(ratios)), start=1)}
    return [[F(sign(x)) for x in first], [sign(y) * ranks[r] for y, r in zip(second, ratios)]]


def compress_blocks(matrix):
    if not matrix or not matrix[0] or any(len(row) != len(matrix[0]) for row in matrix):
        raise ValueError("expected a nonempty rectangular matrix")
    matrix = [list(map(F, row)) for row in matrix]
    out = [[F(0)] * len(matrix[0]) for _ in matrix]
    for edges in support_blocks(matrix):
        if len(edges) == 1:
            i, j = edges[0]
            out[i][j] = F(sign(matrix[i][j]))
            continue
        row_degree = Counter(i for i, _ in edges)
        col_degree = Counter(j for _, j in edges)
        rows, cols = sorted(row_degree), sorted(col_degree)
        local = [[matrix[i][j] for j in cols] for i in rows]
        if all(d == 2 for d in row_degree.values()) and all(d == 2 for d in col_degree.values()):
            short = compress_cactus(local)
        elif len(rows) == 2 and len(edges) == 2 * len(cols):
            short = rank_two_rows(*local)
        elif len(cols) == 2 and len(edges) == 2 * len(rows):
            short = list(zip(*rank_two_rows(*zip(*local))))
        else:
            try:
                short = compress_rank_two(local)
            except RankAboveTwo as exc:
                raise UnsupportedBlock(
                    f"rank above two in a non-cycle {len(rows)}-by-{len(cols)} "
                    f"block with {len(edges)} edges"
                ) from exc
        for ri, i in enumerate(rows):
            for cj, j in enumerate(cols):
                out[i][j] = short[ri][cj]
    return out


def four_and_six_cycles(m, n):
    """Edge masks of every simple cycle for the independent 3-by-4 block oracle."""
    assert m == 3
    cycles = []
    for rows in combinations(range(m), 2):
        for cols in combinations(range(n), 2):
            cycles.append(sum(1 << (i * n + j) for i in rows for j in cols))
    for cols in combinations(range(n), 3):
        square = sum(1 << (i * n + j) for i in range(m) for j in cols)
        # A 6-cycle in K_{3,3} is the complement of a perfect matching.
        for a, b in product(cols, repeat=2):
            if a != b:
                c = next(j for j in cols if j not in (a, b))
                matching = (1 << a) | (1 << (n + b)) | (1 << (2 * n + c))
                cycles.append(square ^ matching)
    return cycles


def blocks_by_simple_cycles(mask, cycles):
    """Start with single edges and identify all edges lying on a common simple cycle."""
    blocks = [1 << i for i in range(mask.bit_length()) if mask & (1 << i)]
    for cycle in cycles:
        if mask & cycle != cycle:
            continue
        merged, rest = 0, []
        for block in blocks:
            if block & cycle:
                merged |= block
            else:
                rest.append(block)
        blocks = rest + [merged]
    return set(blocks)


def mixed_support():
    """A K_{2,4} and a transposed K_{2,3}, a 6-cycle and a bridge sharing cut vertices."""
    matrix = [[F(0)] * 9 for _ in range(7)]
    eps = F(1, 2**300)
    matrix[0][:4] = [1, -2, F(1, 3), F(7)]
    gains = [F(1), F(1) + eps, F(1) - eps, F(1)]
    for j in range(4):
        matrix[1][j] = abs(matrix[0][j]) * gains[j] * (-1 if j in (1, 2) else 1)
    for i, values in enumerate([(1, -1), (-2, 2), (5, 9)], start=2):
        matrix[i][3:5] = values
    for i, j, a in [(4, 5, -1), (4, 7, 3), (5, 5, 7), (5, 6, 4),
                    (6, 6, 2), (6, 7, -5), (6, 8, 42)]:
        matrix[i][j] = a
    return matrix


def main():
    counts, rng = Counter(), Random(1502)
    palette = [F(-7), F(-1), F(-1, 2), F(1, 3), F(1), F(3, 2), F(5)]
    cycles = four_and_six_cycles(3, 4)
    for mask in range(1 << 12):
        matrix = masked_matrix(3, 4, mask, rng, palette)
        reference = blocks_by_simple_cycles(mask, cycles)
        actual = {sum(1 << (4 * i + j) for i, j in block) for block in support_blocks(matrix)}
        assert reference == actual
        counts["supports with independently checked blocks"] += 1
        try:
            short = compress_blocks(matrix)
        except UnsupportedBlock:
            counts["rejected supports"] += 1
            continue
        check_minors(matrix, short, counts)
        if not matrix[-1][-1]:
            check_lp(matrix, short, counts)
        if any(b.bit_count() >= 6 and b not in cycles for b in reference):
            counts["accepted matrices beyond cactus"] += 1

    # All sign patterns on K_{2,3} with a near tie and an exact tie in the same order.
    for signs in product((-1, 1), repeat=6):
        matrix = [[s * a for s, a in zip(signs[:3], (1, 2, 7))],
                  [s * a for s, a in zip(signs[3:], (1, 2 * (1 + F(1, 2**512)), 7))]]
        check_minors(matrix, compress_blocks(matrix), counts)
    k = 80
    fan = [[F(-2) ** (j - k // 2) for j in range(k)],
           [F(3) ** (j // 7) for j in range(k)]]
    for matrix in [fan, list(zip(*fan)), mixed_support()]:
        check_minors(matrix, compress_blocks(matrix), counts)

    control = [[1, 1, 1], [1, 2, 3]]
    assert determinant([row[1:] for row in compress_blocks(control)]) > 0
    dense_rank_two = [[1, 1, 1], [1, 2, 3], [1, 4, 7]]
    check_minors(dense_rank_two, compress_blocks(dense_rank_two), counts)
    # Local numerical rank two and a full-rank 6-cycle sharing the third row.
    glued = [[1, 1, 1, 0, 0, 0], [1, 2, 3, 0, 0, 0], [1, 4, 7, 1, 0, -2],
             [0, 0, 0, -1, 3, 0], [0, 0, 0, 0, 4, 5]]
    bordered_lp = [[row[j] for j in (0, 1, 3, 4, 5, 2)] for row in glued]
    short = compress_blocks(bordered_lp)
    check_minors(bordered_lp, short, counts)
    check_lp(bordered_lp, short, counts)
    try:
        compress_blocks([[1, 1, 1], [1, 2, 4], [1, 3, 9]])
    except UnsupportedBlock:
        pass
    else:
        raise AssertionError("rank-three K_{3,3} must be reported as unsupported")
    for label in sorted(counts):
        print(f"{label}: {counts[label]}")
    print("controls: K_{2,3} preserves the positive minor; K_{3,3} accepts rank 2, rejects rank 3")


if __name__ == "__main__":
    main()
