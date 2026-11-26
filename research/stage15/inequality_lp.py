"""Exact certificates for max c·x with Ax ≤ b and free x, using interval messages.

Run python3 -B research/stage15/inequality_lp.py to check the original certificates.
The local LP backend is the fixed-dimensional enumeration in block_intervals.py.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

if __package__:
    from .block_intervals import FREE, NONNEG, Interval, IntervalLP, dot, point
    from .check_cactus import independent_rows, lp_profiles
else:
    from block_intervals import FREE, NONNEG, Interval, IntervalLP, dot, point
    from check_cactus import independent_rows, lp_profiles


def feasible_point(model, rows, columns):
    """Fix a feasible value of each coordinate, including unbounded free variables."""
    fixed = columns.copy()
    result = []
    for j in range(model.n):
        interval = model.query(rows, fixed, model.m + j)
        if interval is None:
            raise ValueError("expected a nonempty feasible set")
        value = F(0)
        if interval.lo is not None and interval.lo > 0:
            value = interval.lo
        elif interval.hi is not None and interval.hi < 0:
            value = interval.hi
        fixed[j] = point(value)
        result.append(value)
    return result


def positive_share(maximum, count):
    return min(F(1), maximum) / count if maximum is not None else F(1, count)


def inequality_lp(a, b, c, rank_limit):
    """Return a strictly complementary optimum, a Farkas vector, or a point and ray."""
    m, n = len(a), len(c)
    if m != len(b) or any(len(row) != n for row in a):
        raise ValueError("inconsistent matrix, right-hand side or objective dimensions")
    if not n:
        violated = next((i for i, h in enumerate(b) if h < 0), None)
        if violated is None:
            return {"status": "optimal", "x": [], "y": [F(h == 0) for h in b]}
        y = [F(0)] * m
        y[violated] = -F(1) / b[violated]
        return {"status": "infeasible", "y": y}
    model = IntervalLP([*a, c], rank_limit)
    rows = [Interval(None, F(h)) for h in b] + [FREE]
    columns = [FREE] * n
    value = model.query(rows, columns, m)
    if value is None:
        y, _ = model.infeasible_multipliers(rows, columns)
        return {"status": "infeasible", "y": y[:-1]}
    if value.hi is None:
        direction_rows = [Interval(None, F(0))] * m + [point(1)]
        return {"status": "unbounded", "x": feasible_point(model, rows, columns),
                "ray": feasible_point(model, direction_rows, columns)}

    # All row extrema refer to the same original optimal face.
    rows[-1] = point(value.hi)
    tightened = rows.copy()
    tight = []
    for i in range(m):
        load = model.query(rows, columns, i)
        slack = None if load.lo is None else F(b[i]) - load.lo
        share = positive_share(slack, m)
        tightened[i] = Interval(None, F(b[i]) - share)
        if share == 0:
            tight.append(i)
    x = feasible_point(model, tightened, columns)
    y = [F(0)] * m
    if tight:
        dual = IntervalLP([[a[i][j] for i in tight] for j in range(n)], rank_limit)
        equations = [point(h) for h in c]
        nonnegative = [NONNEG] * len(tight)
        positive = []
        for j in range(len(tight)):
            allowed = dual.query(equations, nonnegative, dual.m + j)
            share = positive_share(allowed.hi, len(tight))
            if share <= 0:
                raise ArithmeticError("a universally tight row lacks a positive dual multiplier")
            positive.append(Interval(share, None))
        for i, weight in zip(tight, feasible_point(dual, equations, positive)):
            y[i] = weight
    return {"status": "optimal", "x": x, "y": y}


def reference_status(a, b, c):
    """Independent basis enumeration after writing x as the difference of two variables."""
    m = len(a)
    constraints = [list(row) + [-v for v in row] + [int(i == j) for j in range(m)] + [b[i]]
                   for i, row in enumerate(a)]
    objective = [-v for v in c] + list(c) + [0] * (m + 1)
    return lp_profiles(constraints + [objective])[1]


def main():
    counts = Counter()

    def check(a, b, c, k):
        result = inequality_lp(a, b, c, k)
        status = result["status"]
        assert status == reference_status(a, b, c)
        if status == "infeasible":
            y = result["y"]
            assert all(v >= 0 for v in y) and dot(b, y) == -1
            assert all(sum(row[j] * v for row, v in zip(a, y)) == 0 for j in range(len(c)))
            assert sum(v > 0 for v in y) <= len(independent_rows(a)) + 1
        else:
            x = result["x"]
            slack = [h - dot(row, x) for row, h in zip(a, b)]
            assert all(v >= 0 for v in slack)
            if status == "unbounded":
                ray = result["ray"]
                assert all(dot(row, ray) <= 0 for row in a) and dot(c, ray) == 1
            else:
                y = result["y"]
                assert all(sum(row[j] * v for row, v in zip(a, y)) == c[j] for j in range(len(c)))
                assert all(v >= 0 and s * v == 0 and s + v > 0 for s, v in zip(slack, y))
                assert dot(c, x) == dot(b, y)
        counts[status] += 1

    for u, v, h, k, cost in product((-1, 0, 1), repeat=5):
        check([[u], [v]], [h, k], [cost], 1)
    check([[-1, 0], [1, 0], [1, 0], [0, 1], [0, -1]], [0, 2, 2, 3, 0], [1, 0], 2)
    check([[0, 0], [0, 0], [-1, 0], [0, 1]], [0, 1, 0, 5], [0, 0], 2)
    check([[1, 1, 1], [1, 2, 3], [3, 1, 2]], [2**145 + 7, 1, 1], [0, 1, 0], 3)
    check([], [], [0, 0], 1)
    check([], [], [1, -1], 1)
    check([[], []], [0, 2], [], 0)
    check([[], []], [-1, 0], [], 0)
    rng = Random(1518)
    for _ in range(27):
        a = [[rng.randrange(-2, 3) for _ in range(2)] for _ in range(3)]
        check(a, [rng.randrange(-3, 4) for _ in a], [rng.randrange(-2, 3) for _ in range(2)], 2)
    print(f"{sum(counts.values())} inequality LP certificates checked exactly: {dict(sorted(counts.items()))}")


if __name__ == "__main__":
    main()
