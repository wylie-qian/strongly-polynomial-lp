"""Check the signed mother-minor substitutions for actual restricted block bases."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations

from check_matrix_progress import basis_tableau, determinant, dual_chart, independent_rows


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def check_mother(matrix, n, counts):
    coords = tuple(range(n))
    columns = [[row[j] for row in matrix] for j in coords]

    @lru_cache(maxsize=None)
    def mother_minor(chosen):
        return determinant([[row[j] for j in chosen] for row in matrix])

    for zeros in subsets(coords):
        priority = (*zeros, *(j for j in coords if j not in zeros))
        selected = independent_rows([columns[j] for j in priority])
        basis = tuple(priority[i] for i in selected)
        fixed = sum(j in zeros for j in basis)
        assert len(basis) == len(matrix) and all(j in zeros for j in basis[:fixed])
        free = basis[fixed:]
        table = basis_tableau(matrix, basis)[fixed:]
        assert all(row[j] == 0 for row in table for j in zeros)
        dual, rest = dual_chart(table, free, n)
        block = [row + [0] * n for row in table] + [[0] * n + row for row in dual]
        denom = mother_minor(basis)

        @lru_cache(maxsize=None)
        def primal_minor(row_indices, chosen):
            replaced = list(basis)
            for row, col in zip(row_indices, chosen, strict=True):
                replaced[fixed + row] = col
            return mother_minor(tuple(replaced)) / denom

        @lru_cache(maxsize=None)
        def dual_minor(row_indices, chosen):
            rows = [rest[i] for i in row_indices]
            cols = list(chosen)
            sign = 1
            for col in chosen:
                if col in free:
                    continue
                if col not in rows:
                    return F(0)
                i, j = rows.index(col), cols.index(col)
                sign *= (-1) ** (i + j)
                rows.pop(i)
                cols.pop(j)
            sign *= (-1) ** len(rows)
            return sign * primal_minor(tuple(free.index(j) for j in cols), tuple(rows))

        for rows in subsets(coords):
            top = tuple(i for i in rows if i < len(free))
            bottom = tuple(i - len(free) for i in rows if i >= len(free))
            for cols in combinations(range(2 * n), len(rows)):
                plus = tuple(j for j in cols if j < n)
                minus = tuple(j - n for j in cols if j >= n)
                predicted = F(0)
                if len(top) == len(plus):
                    predicted = primal_minor(top, plus) * dual_minor(bottom, minus)
                actual = determinant([[block[i][j] for j in cols] for i in rows])
                assert actual == predicted, (matrix, zeros, basis, rows, cols, actual, predicted)
                counts['block minors'] += 1
                counts['nonzero block minors'] += actual != 0
                counts['mixed nonzero block minors'] += bool(top and bottom and actual)
        counts['restrictions'] += 1
    counts['mother matrices'] += 1


def main():
    examples = (
        ([], 3),
        ([[0, -3, 0, 2]], 4),
        ([[1, 2, 0, -1], [0, 0, 1, 3]], 4),
        ([[F(1, 2), -1, 2, 0], [3, 1, -2, 1], [0, F(1, 3), 1, -1]], 4),
        ([[0, 2, 1], [2, -1, 0], [-1, 3, 2]], 3),
    )
    counts = Counter()
    for matrix, n in examples:
        check_mother(matrix, n, counts)
    print(dict(counts))


if __name__ == '__main__':
    main()
