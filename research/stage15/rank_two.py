"""Replace an exact matrix of rank at most two by short integers with the same minor signs.

Run python3 research/stage15/rank_two.py to compare with independent determinants.
"""
from fractions import Fraction
from functools import cmp_to_key


class RankAboveTwo(ValueError):
    """The proposed local matrix has rank at least three."""


def sign(x):
    return (x > 0) - (x < 0)


def det2(u, v):
    return u[0] * v[1] - u[1] * v[0]


def short_directions(vectors):
    """Realize the signed directions by (1, rank), its negative, or the origin."""
    order = []
    short = [(0, 0)] * len(vectors)
    for i, (x, y) in enumerate(vectors):
        direction = sign(y) or sign(x)
        if direction:
            order.append(((direction * x, direction * y), direction, i))
    # In the half-plane y>0 together with the positive x-axis, positive
    # determinant means that the first direction has the smaller polar angle.
    order.sort(key=cmp_to_key(lambda left, right: -sign(det2(left[0], right[0]))))
    previous = None
    rank = 0
    for vector, direction, i in order:
        if previous is None or det2(previous, vector) != 0:
            rank += 1
        short[i] = (direction, direction * rank)
        previous = vector
    return short


def compress_rank_two(matrix):
    """Return integers of magnitude at most rows+columns, preserving every minor sign.

    Entries accept exact rational input through Fraction. Empty dimensions and
    zero rows or columns are allowed. A matrix of rank above two raises
    RankAboveTwo. The factorization uses no division by an input entry.
    """
    a = [list(map(Fraction, row)) for row in matrix]
    m = len(a)
    n = len(a[0]) if m else 0
    if any(len(row) != n for row in a):
        raise ValueError("expected a rectangular matrix")
    first = next(((i, j) for i in range(m) for j in range(n) if a[i][j]), None)
    if first is None:
        return [[0] * n for _ in range(m)]
    r, s = first
    second = next(((i, j) for i in range(m) for j in range(n)
                   if a[r][s] * a[i][j] != a[r][j] * a[i][s]), None)
    if second is None:
        # A rank-one sign pattern still factors as a signed outer product.
        return [[sign(x) for x in row] for row in a]

    t, u = second
    pivot = a[r][s] * a[t][u] - a[r][u] * a[t][s]
    orientation = sign(pivot)
    rows = [(orientation * (row[s] * a[t][u] - row[u] * a[t][s]),
             orientation * (a[r][s] * row[u] - a[r][u] * row[s])) for row in a]
    columns = [(-a[t][j], a[r][j]) for j in range(n)]
    for i in range(m):
        for j in range(n):
            if det2(rows[i], columns[j]) != abs(pivot) * a[i][j]:
                raise RankAboveTwo("rank exceeds two")

    vectors = short_directions(rows + columns)
    short_rows, short_columns = vectors[:m], vectors[m:]
    return [[det2(row, col) for col in short_columns] for row in short_rows]


def main():
    from collections import Counter
    from random import Random

    from check_cactus import check_lp, check_minors, independent_rows

    rng = Random(1511)
    counts = Counter()

    def check(matrix, expected_status=None):
        result = compress_rank_two(matrix)
        assert len(result) == len(matrix)
        assert all(len(row) == len(matrix[0]) for row in result)
        bound = len(matrix) + (len(matrix[0]) if matrix else 0)
        assert all(type(x) is int and abs(x) <= bound for row in result for x in row)
        if matrix and matrix[0]:
            assert len(independent_rows(matrix)) <= 2
            check_minors(matrix, result, counts)
        if expected_status is not None:
            check_lp(matrix, result, counts, expected_status)
        return result

    def reject(matrix):
        assert len(independent_rows(matrix)) > 2
        try:
            compress_rank_two(matrix)
        except RankAboveTwo:
            counts["higher-rank rejections"] += 1
        else:
            raise AssertionError("accepted a matrix of rank above two")

    def product(rows, cols):
        return [[x * a + y * b for a, b in cols] for x, y in rows]

    assert check([]) == []
    assert check([[], []]) == [[], []]
    check([[0] * 4 for _ in range(3)])
    check([[0, 0, 0], [0, 2, -3], [0, -4, 6]])
    eps = Fraction(1, 2**600)
    directions = [(0, 0), (0, 2), (0, -3), (1, 1), (-2, -2), (1, 1 + eps)]
    check(product(directions, [(1, -1), (-2, 2), (0, 0), (1, -1 - eps)]))
    check([[1, -2, 0, 1], [0, 0, 0, 0], [1, -2, -3, 0]], "unbounded")
    check([[1, 1, 1], [2, 2, 2], [-1, -1, 0]], "optimal")
    # (2, -1) annihilates all variable columns and has negative dot product with b.
    check([[2, -3, 1], [4, -6, 3], [0, 0, 0]], "infeasible")
    # Rank-three rejection must survive a perturbation tiny relative to every pivot.
    reject([[1, 1, 1], [1, 1 + eps, 1], [1, 1, 1 + eps]])

    for _ in range(120):
        m, n = rng.randrange(1, 7), rng.randrange(1, 7)

        def vector():
            return tuple(Fraction(rng.randrange(-3, 4), rng.randrange(1, 5)) for _ in range(2))

        check(product([vector() for _ in range(m)], [vector() for _ in range(n)]))
    for _ in range(32):
        matrix = [[rng.randrange(-4, 5) for _ in range(5)] for _ in range(4)]
        if len(independent_rows(matrix)) > 2:
            reject(matrix)
        else:
            check(matrix)

    # Two dense 3-by-3 rank-two blocks share one row. Their union can have
    # larger rank. Test the mixed minors after compressing the blocks separately.
    left = product([(1, 1), (-3, -1), (1, 2)], [(1, 1), (1, 4), (5, 1)])
    right = product([(1, 2), (3, 1), (-2, -1)], [(1, 3), (2, 1), (5, 1)])

    def join_first_row(a, b):
        return ([a[0] + b[0]] + [row + [0] * len(b[0]) for row in a[1:]]
                + [[0] * len(a[0]) + row for row in b[1:]])

    original = join_first_row(left, right)
    shorter = join_first_row(check(left), check(right))
    reject(original)
    check_minors(original, shorter, counts)
    check_minors(list(zip(*original)), list(zip(*shorter)), counts)
    for label in sorted(counts):
        print(f"{label}: {counts[label]}")


if __name__ == "__main__":
    main()
