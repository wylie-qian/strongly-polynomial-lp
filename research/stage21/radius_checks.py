"""Exact finite checks for the separated-chart radius arguments in radius.md."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage19.certificate_histories import RecodedCachedCalibration, box_maxima, make_chart


def parity(order):
    inversions = sum(x > y for i, x in enumerate(order) for y in order[i + 1 :])
    return (-1) ** inversions


def determinant(matrix):
    return sum(
        parity(p) * prod(row[j] for row, j in zip(matrix, p))
        for p in permutations(range(len(matrix)))
    )


def minor(matrix, rows, columns):
    return determinant([[matrix[i][j] for j in columns] for i in rows])


def sign(number):
    return (number > 0) - (number < 0)


def matching(size, ranks):
    """Return a perfect matching, represented by the columns in row order."""
    owner = {}

    def augment(i, seen):
        for j in range(size):
            if (i, j) not in ranks or j in seen:
                continue
            seen.add(j)
            if j not in owner or augment(owner[j], seen):
                owner[j] = i
                return True
        return False

    if any(not augment(i, set()) for i in range(size)):
        return None
    columns = [0] * size
    for j, i in owner.items():
        columns[i] = j
    return tuple(columns)


def leading_matching(size, ranks):
    """Lexicographically avoid the largest edge on each symmetric difference."""
    active = dict(ranks)
    if matching(size, active) is None:
        return None
    for edge in sorted(ranks, key=ranks.get, reverse=True):
        del active[edge]
        if matching(size, active) is None:
            active[edge] = ranks[edge]
    return matching(size, active)


def test_graphs():
    total = feasible = 0
    order = (4, 2, 5, 8, 1, 9, 7, 3, 6)
    # Arbitrary distinct ranks, including non-row-major order and missing edges.
    for mask in range(1 << 9):
        ranks = {divmod(i, 3): order[i] for i in range(9) if mask >> i & 1}
        options = [
            p for p in permutations(range(3))
            if all((i, j) in ranks for i, j in enumerate(p))
        ]
        expected = min(options, key=lambda p: sum(4 ** ranks[i, j]
                                                   for i, j in enumerate(p)),
                       default=None)
        assert leading_matching(3, ranks) == expected
        feasible += expected is not None
        total += 1
    return total, feasible


def test_zero_quote_and_determinants():
    logs = (8, 32, 128, 512)
    identity = [[1, 0], [0, 1]]
    tested_minors = 0
    quotes = 0
    for signs in product((-1, 1), repeat=4):
        g = [[Fraction(signs[2 * i + j], 1 << logs[2 * i + j])
              for j in range(2)] for i in range(2)]
        c = [identity[i] + g[i] for i in range(2)]
        dual = [[-g[j][i] for j in range(2)] + identity[i] for i in range(2)]
        for u in c:
            for v in dual:
                assert sum(x * y for x, y in zip(u, v)) == 0
        pair = [row + [0] * 4 for row in c] + [[0] * 4 + row for row in dual]
        basis = []
        seen = []
        for i, expected_pivot in enumerate((0, 1, 6, 7)):
            choices = [(j, minor(pair, range(i + 1), basis + [j]))
                       for j in range(8) if j not in basis]
            pivot = max(choices, key=lambda entry: abs(entry[1]))[0]
            assert pivot == expected_pivot
            if i < 2:
                for j, det in choices:
                    if j in (2, 3):
                        assert det == g[i][j - 2]
                        seen.append(abs(det))
            basis.append(pivot)
        assert seen == [Fraction(1, 1 << ell) for ell in logs]
        # This uses actual cofactor rows for both greedy and terminal basis checks.
        for i, pivot in enumerate(basis):
            checks = [abs(minor(pair, range(4), basis[:i] + [j] + basis[i + 1 :]))
                      for j in range(8)]
            assert checks[pivot] == 1 and max(checks) == 1
        for k in range(3):
            for rows in combinations(range(2), k):
                for cols in combinations(range(2), k):
                    ranks = {(i, j): 1 + 2 * x + y
                             for i, x in enumerate(rows) for j, y in enumerate(cols)}
                    chosen = leading_matching(k, ranks)
                    lead = parity(chosen) * prod(g[rows[i]][cols[j]]
                                                  for i, j in enumerate(chosen))
                    exact = minor(g, rows, cols)
                    assert sign(exact) == sign(lead)
                    assert abs(exact / lead - 1) <= Fraction(1, 1 << (logs[0] // 2))
                    tested_minors += 1
        quotes += 1
    return quotes, tested_minors


def test_types():
    # Include single edges, true ties between repeated affine expressions, and
    # the two-edge leading term of the full chart minor with nonconstant levels.
    precision = 1
    n = 4
    type_bound = 1 << (precision + 2)
    base = 8 * (n + 1) * (type_bound + 1)
    floor = 2 * base + 2 * (precision + n * (2 * n).bit_length() + 10)
    levels = [floor + 11]
    for i in range(3):
        levels.append(base * levels[-1] + 13 + i)
    sets = [(), (0,), (1,), (2,), (3,), (1, 2)]
    original = [-sum(levels[i] for i in e) for e in sets]
    recoded = [-sum(base ** (i + 1) for i in e) for e in sets]
    tested = zeros = 0

    def visit(i, budget, x, y):
        nonlocal tested, zeros
        if i == len(sets):
            assert sign(x) == sign(y)
            tested += 1
            zeros += x == 0
            return
        for a in range(-budget, budget + 1):
            visit(i + 1, budget - abs(a), x + a * original[i], y + a * recoded[i])

    for constant in range(-type_bound, type_bound + 1):
        visit(0, type_bound - abs(constant), constant, constant)
    return tested, zeros


def test_original_zero_calibration():
    # The initial exponents fit the original digit tail after its first retry.
    # Use the repository's recoder and label LP on this fully realized example.
    g = [[Fraction(1, 1 << 8), Fraction(-1, 1 << 32)],
         [Fraction(1, 1 << 128), Fraction(1, 1 << 512)]]
    positive, negative = make_chart(g)
    cal = RecodedCachedCalibration(positive, negative, 4)
    table, pivots, _ = cal.terminal_chart((0, 0, 0, 0))
    assert pivots == (0, 1, 6, 7)
    assert sorted(cal.proxy_pairs) == [-512, -128, -32, -8, 0]
    maxima = box_maxima([row[:4] for row in table[:2]], -cal.eps, Fraction(2))
    labels = tuple(1 if x >= Fraction(1, 4) else -1 for x in maxima)
    assert labels == (1, 1, -1, -1) and cal.restarts == 1
    return cal.requests, cal.restarts, labels


def test_peeler_bound():
    # Inputs are exponents of powers of two. The enormous original denominators
    # never have to be materialized to check the published acceptance bound.
    m = 9
    type_bound = 32

    def digit_bound(k):
        return 2 ** (k * (k + 1)) * (200 * (k + 1) * type_bound) ** (k + 1)

    largest = digit_bound(m)
    radius = 100 * type_bound * largest
    first = 3 * m * radius + 10
    ratio = max(8 * type_bound, 4 * m * m * largest) + 10
    levels = [first * ratio ** i for i in range(m)]
    for j, next_level in enumerate(levels):
        known = levels[j - 1] if j else 0
        cap = j * j * digit_bound(j) * known + 100 * type_bound * j * digit_bound(j) + 2
        assert next_level > cap
    difference = levels[-1] - levels[-2] - levels[-4] + levels[-5]
    assert 3 * difference > 2 * levels[-1]
    for row0, row1, col0, col1 in product((-7, 0, 29), repeat=4):
        # Index a 3 x 3 chart at its last two rows and columns.
        a, b = levels[-5] + row0 + col0, levels[-4] + row0 + col1
        c, d = levels[-2] + row1 + col0, levels[-1] + row1 + col1
        assert (d - c) - (b - a) == difference
    return len(levels)


if __name__ == "__main__":
    print("3x3 graphs, feasible", *test_graphs())
    print("zero-price signed charts, exact signed minors", *test_zero_quote_and_determinants())
    print("original recoded zero quote: requests, restarts, labels", *test_original_zero_calibration())
    print("bounded affine tests, exact ties", *test_types())
    print("successive exponents exceeding old acceptance bound", test_peeler_bound())
