"""Exact reference for a true chart separated from the short chart by rank one.

The small-instance oracle enumerates vertices and rays of polyhedra with the
short left matrix. The polynomial algorithm in rank-one.md uses linear
optimization over the same polyhedra. All returned witnesses are checked on
the true chart.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage15.block_intervals import dot, solve_square
from research.stage15.check_cactus import basis_tableau, independent_rows


def chart_normals(table):
    r = len(table)
    return [tuple(int(i == j) for j in range(r)) for i in range(r)] + list(zip(*table))


def rank_one_factors(matrix, short):
    residual = [[a-b for a, b in zip(row, approx)] for row, approx in zip(matrix, short)]
    pivot = next(((i, j) for i, row in enumerate(residual)
                  for j, value in enumerate(row) if value), None)
    if pivot is None:
        return [F(0)] * len(matrix), [F(0)] * len(matrix[0])
    i, j = pivot
    a = [F(row[j]) for row in residual]
    b = [F(value) / a[i] for value in residual[i]]
    if any(value != u*v for row, u in zip(residual, a) for value, v in zip(row, b)):
        return None
    return a, b


def vertices(normals, rhs, normalized):
    """Vertices of Ax >= rhs, with optional simplex normalization on x >= 0."""
    r = len(normals[0])
    base = [[1] * r] if normalized else []
    base_rhs = [1] if normalized else []
    points = set()
    for active in combinations(range(len(normals)), r - len(base)):
        x = solve_square(base + [normals[i] for i in active],
                         base_rhs + [rhs[i] for i in active])
        if x is not None and all(dot(row, x) >= value for row, value in zip(normals, rhs)):
            points.add(tuple(x))
    return sorted(points)


def balanced_generators(generators, normal):
    """Intersect a finitely generated cone with a single linear hyperplane."""
    positive, negative = [], []
    for v in generators:
        value = dot(normal, v)
        if value > 0:
            positive.append((v, value))
        elif value < 0:
            negative.append((v, -value))
        else:
            yield v
    for (u, u_value), (v, v_value) in product(positive, negative):
        yield tuple(v_value*x + u_value*y for x, y in zip(u, v))


def rank_one_witness(matrix, short):
    """One relative-interior witness for the covered side; None on rank > 1."""
    factors = rank_one_factors(matrix, short)
    if factors is None:
        return None
    a, b = factors
    normals = chart_normals(short)
    rays = vertices(normals, [0] * len(normals), normalized=True)
    result = [F(0)] * len(a)
    for sigma in (-1, 0, 1):
        rhs = [0] * len(a) + [-sigma * v for v in b]
        points = vertices(normals, rhs, normalized=False)
        if not points:
            continue
        generators = [(*v, 1) for v in points] + [(*v, 0) for v in rays]
        balanced = balanced_generators(generators, [*a, -sigma])
        total = [F(0)] * (len(a) + 1)
        for gen in balanced:
            total = [x + y for x, y in zip(total, gen)]
        if total[-1] > 0:
            x = [v / total[-1] for v in total[:-1]]
            assert dot(a, x) == sigma
            result = [u + v for u, v in zip(result, x)]
    witness = tuple(dot(row, result) for row in chart_normals(matrix))
    assert all(v >= 0 for v in witness)
    return witness


def dual_table(matrix):
    return [tuple(-v for v in row) for row in zip(*matrix)]


def exact_support(matrix):
    """Independently inspect the normalized true cone, bypassing the short chart."""
    normals = chart_normals(matrix)
    points = vertices(normals, [0] * len(normals), normalized=True)
    return [any(dot(row, p) > 0 for p in points) for row in normals]


def check_pair(matrix, short, counts):
    primal = rank_one_witness(matrix, short)
    dual = rank_one_witness(dual_table(matrix), dual_table(short))
    p_support, d_support = ([v > 0 for v in witness] for witness in (primal, dual))
    assert p_support == exact_support(matrix)
    assert d_support == exact_support(dual_table(matrix))
    dual = dual[len(matrix[0]):] + dual[:len(matrix[0])]
    assert dot(primal, dual) == 0 and all(x+y > 0 for x, y in zip(primal, dual))
    counts["chart pairs"] += 1
    counts["complementary coordinate decisions"] += len(primal)


def cold_feasibility(rows, rhs):
    """Try the short-integer chart at empty history and return an Ax <= b certificate."""
    nvars = len(rows[0])
    generators = [[1, *rhs], *[[0, *(-row[j] for row in rows)] for j in range(nvars)]]
    indices = independent_rows(generators)
    basis = [generators[i] for i in indices]
    pivots = independent_rows(zip(*basis))
    other = [j for j in range(len(rhs) + 1) if j not in pivots]
    tableau = basis_tableau(basis, pivots)
    if other:
        actual = [[row[j] for j in other] for row in tableau]
        # The cold test in rank-one.md. Fix the lower integer on a tie.
        short = [[min(range(-2, 3), key=lambda h: abs(x-h)) for x in row] for row in actual]
        primal = rank_one_witness(actual, short)
        if primal is None:
            return "rank test declined", None
    else:
        primal = (F(1),) * len(pivots)
    positive = dict(zip(pivots + other, primal))
    if positive[0]:
        point = solve_square([[row[j] for row in basis] for j in pivots],
                             [positive[j]/positive[0] for j in pivots])
        coefficients = dict(zip(indices, point))
        assert coefficients[0] == 1
        x = [coefficients.get(j+1, 0) for j in range(nvars)]
        assert all(dot(row, x) <= value for row, value in zip(rows, rhs))
        return "feasible certificate", x
    dual = rank_one_witness(dual_table(actual), dual_table(short))
    negative = dict(zip(other + pivots, dual))
    assert negative[0] > 0
    y = [negative[j+1]/negative[0] for j in range(len(rhs))]
    assert min(y) >= 0 and dot(rhs, y) == -1
    assert all(dot(column, y) == 0 for column in zip(*rows))
    return "Farkas certificate", y


def check():
    counts, rng = Counter(), Random(1711)
    half = F(1, 2)
    for r, s in product(range(1, 4), repeat=2):
        for trial in range(5):
            short = [[rng.choice((-half, 0, half)) for _ in range(s)] for _ in range(r)]
            a = [rng.choice((-2, -1, 1, 2)) for _ in range(r)]
            b = [rng.choice((-2, -1, 1, 2)) for _ in range(s)]
            scale = (F(0), F(1, 64), F(-1, 128), F(3), F(1, 257))[trial]
            matrix = [[short[i][j] + scale*a[i]*b[j] for j in range(s)] for i in range(r)]
            check_pair(matrix, short, counts)

    short = [[half, -half], [-half, half]]
    for sign in (-1, 1):
        data = [short[0], [-half, half + sign*F(1, 2**127)]]
        check_pair(data, short, counts)
        assert all(v > 0 for v in rank_one_witness(data, short)) == (sign > 0)
    assert rank_one_witness([[1, 0], [0, 1]], [[0, 0], [0, 0]]) is None

    # A genuine p=0 reply (with the manuscript's cutoff) whose 1/3 entry rounds.
    from research.stage17.real_trace import ColdCalibration
    matrix = [[half, half], [half, F(1, 3)]]
    positive = [[1, 0, *matrix[0]], [0, 1, *matrix[1]]]
    neg = dual_table(matrix)
    negative = [[*neg[0], 1, 0], [*neg[1], 0, 1]]
    calibration = ColdCalibration(positive, negative, 4)
    reply, pivots = calibration.ask((0, 0, 0, 0))
    assert pivots[:2] == (0, 1) and calibration.restarts == 0
    actual_short = [row[2:4] for row in reply[:2]]
    assert actual_short != matrix
    check_pair(matrix, actual_short, counts)

    for p, q in product(range(-3, 4), repeat=2):
        status, _ = cold_feasibility([[1], [-1]], [p, q])
        assert status == ("feasible certificate" if p+q >= 0 else "Farkas certificate")
        counts[status] += 1
    for _ in range(40):
        data = [[rng.randint(-4, 4) for _ in range(2)] for _ in range(4)]
        rhs = [rng.randint(-4, 4) for _ in data]
        status, _ = cold_feasibility(data, rhs)
        counts[status] += 1
    assert counts["rank test declined"] > 0
    return dict(counts)


if __name__ == "__main__":
    print(check())
