"""Select small LP certificates on compressed data and reconstruct them on the original data.

The reference solver enumerates bases on the short side to test the transfer theorem.
It does not implement the polynomial-time LP subsolver used in the operation bound.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

if __package__:
    from .block_compression import compress_blocks
    from .check_cactus import basis_tableau, independent_rows, lp_profiles
else:
    from block_compression import compress_blocks
    from check_cactus import basis_tableau, independent_rows, lp_profiles


@dataclass(frozen=True)
class Choice:
    status: str
    rows: tuple
    columns: tuple
    entering: int | None = None


def farkas_equations(matrix):
    """Augment nonnegative y+, y-, s by the right-hand side of the normalized system."""
    m, n = len(matrix) - 1, len(matrix[0]) - 1
    equations = []
    for j in range(n + 1):
        column = [matrix[i][j] for i in range(m)]
        slack = [-int(k == j) for k in range(n)]
        equations.append(column + [-v for v in column] + slack + [-int(j == n)])
    return equations


def choose_on_short(matrix):
    rows, status, profiles = lp_profiles(matrix)
    if status == "infeasible":
        equations = farkas_equations(matrix)
        selected = independent_rows([row[:-1] for row in equations])
        for basis in combinations(range(len(equations[0]) - 1), len(selected)):
            tableau = basis_tableau([equations[i] for i in selected], basis)
            if tableau is not None and all(row[-1] >= 0 for row in tableau):
                return Choice(status, tuple(selected), basis)
        raise AssertionError("short infeasibility requires a Farkas vertex")

    for basis, (tableau, reduced, _) in profiles.items():
        if any(row[-1] < 0 for row in tableau):
            continue
        if status == "optimal" and all(rc >= 0 for rc in reduced):
            return Choice(status, tuple(rows), basis)
        if status == "unbounded":
            for j, rc in enumerate(reduced):
                if rc < 0 and all(row[j] <= 0 for row in tableau):
                    return Choice(status, tuple(rows), basis, j)
    raise AssertionError("short solver did not return a basis for its status")


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), F(0))


def basic_vector(tableau, basis, size):
    result = [F(0)] * size
    for j, row in zip(basis, tableau):
        result[j] = row[-1]
    return tuple(result)


def reconstruct_and_verify(matrix, choice):
    """Use just the chosen indices. Check each returned certificate directly on this matrix."""
    m, n = len(matrix) - 1, len(matrix[0]) - 1
    a = [row[:-1] for row in matrix[:-1]]
    b, c = [row[-1] for row in matrix[:-1]], matrix[-1][:-1]
    rows, basis = choice.rows, choice.columns
    if choice.status == "infeasible":
        equations = farkas_equations(matrix)
        tableau = basis_tableau([equations[i] for i in rows], basis)
        assert tableau is not None
        z = basic_vector(tableau, basis, 2 * m + n)
        assert all(t >= 0 for t in z)
        y = tuple(z[i] - z[m + i] for i in range(m))
        assert all(dot(column, y) == s >= 0 for column, s in zip(zip(*a), z[2 * m:]))
        assert dot(b, y) == -1
        return (y,)

    tableau = basis_tableau([matrix[i] for i in rows], basis)
    assert tableau is not None
    x = basic_vector(tableau, basis, n)
    assert all(t >= 0 for t in x)
    assert all(dot(row, x) == rhs for row, rhs in zip(a, b))
    if choice.status == "unbounded":
        j = choice.entering
        assert j is not None and j not in basis
        d = [F(int(k == j)) for k in range(n)]
        for k, row in zip(basis, tableau):
            d[k] = -row[j]
        scale = -dot(c, d)
        assert scale > 0
        direction = tuple(t / scale for t in d)
        assert all(t >= 0 for t in direction)
        assert all(dot(row, direction) == 0 for row in a)
        assert dot(c, direction) == -1
        return x, direction

    transposed = [[a[i][j] for i in rows] + [c[j]] for j in basis]
    dual = basis_tableau(transposed, range(len(rows)))
    assert dual is not None
    y = basic_vector(dual, rows, m)
    slack = tuple(v - dot(col, y) for v, col in zip(c, zip(*a)))
    assert all(s >= 0 for s in slack)
    assert all(t * s == 0 for t, s in zip(x, slack))
    assert dot(c, x) == dot(b, y)
    return x, y, slack


def main():
    counts = Counter()

    def check(matrix, expected=None, different=False, degenerate=False):
        matrix = [list(map(F, row)) for row in matrix]
        assert matrix[-1][-1] == 0
        short = compress_blocks(matrix)
        choice = choose_on_short(short)
        if expected is not None:
            assert choice.status == expected
        compressed_answer = reconstruct_and_verify(short, choice)
        original_answer = reconstruct_and_verify(matrix, choice)
        counts[choice.status] += 1
        if original_answer != compressed_answer:
            counts["certificates with changed numeric values"] += 1
        if different:
            assert original_answer != compressed_answer
        if degenerate:
            assert choice.status == "optimal"
            assert any(original_answer[0][j] == 0 for j in choice.columns)
        if choice.status == "optimal":
            if any(original_answer[0][j] == 0 for j in choice.columns):
                counts["optimal bases with zero basic variables"] += 1
            if dot(matrix[-1][:-1], original_answer[0]) != dot(
                    short[-1][:-1], compressed_answer[0]):
                counts["changed optimal values"] += 1
        return original_answer

    degenerate_matrix = [[2, 1, 0, 6], [0, 0, 7, 0], [4, 2, 0, 12], [5, 3, 0, 0]]
    x, y, _ = check(degenerate_matrix, "optimal", different=True, degenerate=True)
    assert x == (3, 0, 0) and dot((6, 0, 12), y) == 15
    row_factors = [F(1, 2**203), F(2**151 + 1, 7), 13, F(5, 3)]
    col_factors = [17, F(1, 19), F(1, 2**181 + 1), 23]
    scaled = [[v * row_factors[i] * col_factors[j] for j, v in enumerate(row)]
              for i, row in enumerate(degenerate_matrix)]
    check(scaled, "optimal", different=True, degenerate=True)
    check([[3, 6, 0, 15], [0, 0, 5, 0], [9, 18, 0, 0]], "optimal", degenerate=True)
    check([[2, -3, 1], [4, -6, 3], [0, 0, 0]], "infeasible", different=True)
    check([[2, 5, -9], [3, 7, 0]], "infeasible", different=True)
    check([[2, -3, 5], [4, -6, 10], [-7, 0, 0]], "unbounded", different=True)
    check([[0, 0, 0], [0, 0, 0], [-3, 5, 0]], "unbounded", different=True)
    check([[0, 0, 3], [0, 0, 0]], "infeasible", different=True)
    check([[0, 0, 0], [3, 4, 0]], "optimal")

    for a, b, rhs, c, d in product((-1, 0, 1), repeat=5):
        check([[a, b, rhs], [c, d, 0]])

    rng = Random(15031)
    for _ in range(48):
        # Rank-at-most-two augmented inputs, including dense blocks, exact dependencies and zeros.
        m, n = rng.randrange(1, 4), rng.randrange(1, 4)
        rows = [(rng.randrange(-5, 6), rng.randrange(-5, 6)) for _ in range(m)] + [(1, 0)]
        cols = [(rng.randrange(-5, 6), rng.randrange(-5, 6)) for _ in range(n)] + [(0, 3)]
        check([[dot(r, s) for s in cols] for r in rows])

    for label in sorted(counts):
        print(f"{label}: {counts[label]}")
    print("total:", sum(counts[k] for k in ("optimal", "unbounded", "infeasible")))


if __name__ == "__main__":
    main()
