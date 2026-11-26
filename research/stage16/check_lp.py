"""Small rational Ax <= b certificates using target pricing and coordinate deletion.

The label backend enumerates nonnegative circuits in complementary subspaces.
It supplies the fixed-demand interface for one run, replacing the paper's
online calibration. The decision and witness recovery consume only its labels.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import sys

from demand_search import DemandSearch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "stage15"))
from check_cactus import basis_tableau, independent_rows


def echelon(rows, width):
    rows = [rows[i] for i in independent_rows([row[:width] for row in rows])]
    pivots = independent_rows([[row[j] for row in rows] for j in range(width)])
    return pivots, basis_tableau(rows, pivots)


def kernel(rows, width):
    pivots, tableau = echelon(rows, width)
    basis = []
    for j in range(width):
        if j in pivots:
            continue
        v = [F(0)] * width
        v[j] = F(1)
        for pivot, row in zip(pivots, tableau):
            v[pivot] = -row[j]
        basis.append(v)
    return basis


def solve_equalities(matrix, rhs, width):
    pivots, tableau = echelon([[*row, y] for row, y in zip(matrix, rhs)], width)
    x = [F(0)] * width
    for j, row in zip(pivots, tableau):
        x[j] = row[-1]
    assert all(sum(a * v for a, v in zip(row, x)) == y for row, y in zip(matrix, rhs))
    return x


def floor_log2(q):
    exponent = q.numerator.bit_length() - q.denominator.bit_length()
    return exponent - int(q < F(2)**exponent)


def positive_circuits(equations, dimension):
    for size in range(1, dimension + 1):
        for support in combinations(range(dimension), size):
            reduced = [[row[i] for i in support] for row in equations]
            basis = kernel(reduced, size)
            if len(basis) != 1:
                continue
            v = basis[0]
            if all(x > 0 for x in v) or all(x < 0 for x in v):
                logs = [floor_log2(abs(x)) for x in v]
                yield support, tuple(l - min(logs) + 1 for l in logs)


def circuit_label_oracle(equations, dimension, counts):
    signed = [(h, indices, demands)
              for h, rows in ((1, equations), (-1, kernel(equations, dimension)))
              for indices, demands in positive_circuits(rows, dimension)]
    radius = max(max(demands) for _, _, demands in signed)

    def labels(price):
        required = {}
        tie = False
        for side, indices, demands in signed:
            scores = [a - side * price[i] for i, a in zip(indices, demands)]
            top = max(scores)
            tie |= scores.count(top) > 1
            for j, s in zip(indices, scores):
                if s == top:
                    assert required.setdefault(j, side) == side
        counts["queries"] += 1
        counts["tied queries"] += tie
        counts["queries with unforced slots"] += len(required) < dimension
        checksum = sum((j + 1) * x for j, x in enumerate(price))
        return tuple(required.get(j, 1 if (j + checksum) % 2 else -1)
                     for j in range(dimension))

    return radius, labels


def target_side(equations, dimension, counts):
    radius, labels = circuit_label_oracle(equations, dimension, counts)
    history, old_pairs = [], None
    counts["side decisions"] += 1
    while True:
        search = DemandSearch(dimension, radius, history, (0,))
        if old_pairs is not None:
            assert 4 * search.pairs <= old_pairs
        if not search.pairs:
            return search.signs[0]
        old_pairs = search.pairs
        quote = search.quote()
        history.append((quote, labels(quote)))


def feasibility(matrix, rhs, width, counts):
    """Return a rational feasible point or normalized Farkas multiplier."""
    d = len(rhs) + 1
    generators = [[1, *rhs], *[[0, *(-row[j] for row in matrix)] for j in range(width)]]
    equations = kernel(generators, d)
    sign = target_side(equations, d, counts)
    # On the negative side, the subspace consists of (alpha,y) with b.y=-alpha.
    if sign < 0:
        equations = generators
    active = list(range(d))
    for j in range(1, d):
        trial = [i for i in active if i != j]
        restricted = [[row[i] for i in trial] for row in equations]
        if target_side(restricted, len(trial), counts) > 0:
            active = trial
            counts["accepted deletions"] += 1
        else:
            counts["rejected deletions"] += 1

    line = kernel([[row[i] for i in active] for row in equations], len(active))
    assert len(line) == 1 and line[0][0] != 0
    witness = [F(0)] * d
    for j, value in zip(active, line[0]):
        witness[j] = value / line[0][0]
    assert all(v >= 0 for v in witness)
    if sign > 0:
        x = solve_equalities(matrix, [y - s for y, s in zip(rhs, witness[1:])], width)
        return "feasible", x
    return "infeasible", witness[1:]


def check_cases(cases):
    counts = Counter()
    for matrix, rhs, width, expected in cases:
        status, cert = feasibility(matrix, rhs, width, counts)
        assert status == expected
        if status == "feasible":
            assert len(cert) == width
            assert all(sum(a * x for a, x in zip(row, cert)) <= b
                       for row, b in zip(matrix, rhs))
        else:
            assert len(cert) == len(rhs) and all(y >= 0 for y in cert)
            assert all(sum(row[j] * y for row, y in zip(matrix, cert)) == 0
                       for j in range(width))
            assert sum(b * y for b, y in zip(rhs, cert)) == -1
        counts[status] += 1
    return dict(counts)


def binary_inequalities():
    for a0, a1, b0, b1 in product((-1, 0, 1), repeat=4):
        rows = [(a0, b0), (a1, b1)]
        low = [F(b, a) for a, b in rows if a < 0]
        high = [F(b, a) for a, b in rows if a > 0]
        empty = any(a == 0 and b < 0 for a, b in rows)
        if low and high:
            empty |= max(low) > min(high)
        yield [[a0], [a1]], [b0, b1], 1, "infeasible" if empty else "feasible"


def main():
    cases = [
        ([], [], 2, "feasible"),
        ([[]], [-2], 0, "infeasible"),
        ([[0], [0]], [0, 3], 1, "feasible"),
        ([[0], [0]], [3, -1], 1, "infeasible"),
        ([[1], [-1]], [1, -1], 1, "feasible"),
        ([[1], [-1]], [0, -3], 1, "infeasible"),
        ([[F(1, 2)], [-3]], [1, -7], 1, "infeasible"),
        ([[1, 2], [-2, 1], [1, -1]], [3, 1, -1], 2, "feasible"),
        ([[1, 2], [-2, 1], [1, -3]], [-1, -1, -1], 2, "infeasible"),
        ([[1, 1], [-2, -2], [3, 3]], [1, -2, 3], 2, "feasible"),
        ([[1, 1], [-2, -2], [3, 3]], [1, -3, 3], 2, "infeasible"),
        ([[2, 1], [-1, 2]], [-3, F(1, 3)], 2, "feasible"),
    ]
    print("Selected LPs:", check_cases(cases))
    print("All 81 signed one-variable systems:", check_cases(binary_inequalities()))


if __name__ == "__main__":
    main()
