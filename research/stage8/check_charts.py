"""Exact finite checks for the dense common-lift and long-cycle families."""

from fractions import Fraction as F
from itertools import combinations


def determinant(matrix):
    """Bareiss elimination. The empty determinant is one."""
    rows = [list(row) for row in matrix]
    previous = 1
    sign = 1
    for k in range(len(rows) - 1):
        pivot_row = next((a for a in range(k, len(rows)) if rows[a][k]), None)
        if pivot_row is None:
            return 0
        if pivot_row != k:
            rows[k], rows[pivot_row] = rows[pivot_row], rows[k]
            sign *= -1
        pivot = rows[k][k]
        for a in range(k + 1, len(rows)):
            for b in range(k + 1, len(rows)):
                numerator = rows[a][b] * pivot - rows[a][k] * rows[k][b]
                assert numerator % previous == 0
                rows[a][b] = numerator // previous
        previous = pivot
    return sign * rows[-1][-1] if rows else 1


def subdet(matrix, rows, cols):
    return determinant([[matrix[a][b] for b in cols] for a in rows])


def check_dense(r, s):
    # Python indices start at zero. Formula exponents use the paper's 1..r, 1..s.
    base = [[16 ** ((a + 1) * (b + 1)) for b in range(s)] for a in range(r)]
    square_minors = [(rows, cols) for k in range(1, min(r, s) + 1)
                     for rows in combinations(range(r), k)
                     for cols in combinations(range(s), k)]
    assert all(subdet(base, rows, cols) > 0 for rows, cols in square_minors)
    lower, upper = F(3, 16) ** 2, F(5, 16) ** 2
    offsets = set()
    for a in range(r):
        for b in range(s):
            altered = [row[:] for row in base]
            altered[a][b] *= 2
            assert all(subdet(altered, rows, cols) > 0 for rows, cols in square_minors)
            i, j = min(a, r - 2), min(b, s - 2)
            offset = j - i
            offsets.add(offset)
            scalings = [F(2) ** (4 * offset * k - 2 * k * k) for k in range(1, s + 1)]
            for row, pivot, other in [(i, j, j + 1), (i + 1, j + 1, j)]:
                magnitudes = [entry * scale for entry, scale in zip(base[row], scalings)]
                assert magnitudes[pivot] > 1  # Identity entry has unit scale.
                assert magnitudes.count(max(magnitudes)) == 1
                assert magnitudes[pivot] == max(magnitudes)
                assert magnitudes[other] / magnitudes[pivot] == F(1, 4)
            product = F(altered[i][j + 1] * altered[i + 1][j],
                        altered[i][j] * altered[i + 1][j + 1])
            assert product in (F(1, 8), F(1, 32))
            assert not lower <= product <= upper
    assert offsets == set(range(2 - r, s - 1))
    return (r * s + 1) * len(square_minors), r * s


def check_ring(r):
    # With one doubled-exponent edge, every scaled cyclic successor/diagonal
    # ratio equals 2. A private basis scale then puts the two entries at 1/3, 2/3.
    for hidden in range(r):
        gamma = [1] * r
        gamma[hidden] = 2 ** r
        scale = [F(1)]
        for i in range(r - 1):
            scale.append(2 * scale[-1] / gamma[i])
        for i in range(r):
            own = F(3, 2) * scale[i]
            ratios = [scale[i] / (2 * own),
                      gamma[i] * scale[(i + 1) % r] / (2 * own)]
            assert ratios == [F(1, 3), F(2, 3)]
        for missing in range(r):
            # Deleting one edge leaves a path. Solve remaining comparisons exactly.
            path_scale = [None] * r
            start = (missing + 1) % r
            path_scale[start] = F(1)
            for step in range(r - 1):
                i = (start + step) % r
                path_scale[(i + 1) % r] = path_scale[i] / gamma[i]
            for i in range(r):
                if i != missing:
                    assert gamma[i] * path_scale[(i + 1) % r] == path_scale[i]
    return r, r * r


if __name__ == '__main__':
    dense_cases = [(2, 3), (3, 3), (3, 5), (4, 4), (5, 5)]
    dense = [check_dense(r, s) for r, s in dense_cases]
    ring = [check_ring(r) for r in [3, 5, 7, 9]]
    print(f'Dense: {sum(v[0] for v in dense)} exact minors; '
          f'{sum(v[1] for v in dense)} single-cell defects and price witnesses.')
    print(f'Cycles: {sum(v[0] for v in ring)} optimal scalings; '
          f'{sum(v[1] for v in ring)} deleted-chart systems.')
