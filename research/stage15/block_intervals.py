"""Exact block-cut-tree LP using scalar intervals and bounded-rank projected boxes.

Run python3 -B research/stage15/block_intervals.py. No floating-point solver is used.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from random import Random

if __package__:
    from .block_compression import support_blocks
    from .check_cactus import basis_tableau, determinant, independent_rows, lp_profiles
else:
    from block_compression import support_blocks
    from check_cactus import basis_tableau, determinant, independent_rows, lp_profiles


@dataclass(frozen=True)
class Interval:
    lo: F | None = None  # None lower endpoint denotes negative infinity
    hi: F | None = None  # None upper endpoint denotes positive infinity


FREE = Interval()
NONNEG = Interval(F(0), None)


def point(x):
    return Interval(F(x), F(x))


def intersect(intervals):
    lower = max((a.lo for a in intervals if a.lo is not None), default=None)
    upper = min((a.hi for a in intervals if a.hi is not None), default=None)
    return None if lower is not None and upper is not None and lower > upper else Interval(lower, upper)


def interval_sum(intervals):
    lo = None if any(a.lo is None for a in intervals) else sum((a.lo for a in intervals), F(0))
    hi = None if any(a.hi is None for a in intervals) else sum((a.hi for a in intervals), F(0))
    return Interval(lo, hi)


def difference(a, b):
    return Interval(None if a.lo is None or b.hi is None else a.lo - b.hi,
                    None if a.hi is None or b.lo is None else a.hi - b.lo)


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), F(0))


def solve_square(a, b):
    tab = basis_tableau([list(row) + [h] for row, h in zip(a, b)], range(len(a)))
    return None if tab is None else [row[-1] for row in tab]


def normal_lines(vectors, dimension):
    """A normal for each independent tuple of dimension-1 vectors."""
    if dimension == 0:
        return
    for selected in combinations(vectors, dimension - 1):
        q = [(-1) ** j * determinant([row[:j] + row[j + 1:] for row in selected])
             for j in range(dimension)]
        if any(q):
            yield tuple(q)


def range_of_linear_form(inequalities, objective):
    """Exact low-dimensional LP, via vertices and extreme recession rays."""
    normals = [list(a) for a, _ in inequalities]
    rhs = [b for _, b in inequalities]
    ambient = len(objective)
    cols = [[a[j] for a in normals] for j in range(ambient)]
    kept = independent_rows(cols)
    # Quotient out lineality. If the objective varies on the kernel, every value is possible.
    free_objective = len(independent_rows([col + [c] for col, c in zip(cols, objective)])) > len(kept)
    a = [[row[j] for j in kept] for row in normals]
    c = [objective[j] for j in kept]
    lowest = highest = None
    for selected in combinations(range(len(a)), len(kept)):
        vector = solve_square([a[i] for i in selected], [rhs[i] for i in selected])
        if vector is not None and all(dot(row, vector) <= h for row, h in zip(a, rhs)):
            value = dot(c, vector)
            lowest = value if lowest is None else min(lowest, value)
            highest = value if highest is None else max(highest, value)
    if lowest is None:
        return None
    if free_objective:
        return FREE
    lo, hi = lowest, highest
    for h in normal_lines(a, len(kept)):
        for ray in (h, tuple(-x for x in h)):
            if all(dot(row, ray) <= 0 for row in a):
                value = dot(c, ray)
                if value < 0:
                    lo = None
                if value > 0:
                    hi = None
    return Interval(lo, hi)


def box_image(generators, bounds, rank):
    """All finite supporting inequalities of the projected box on sign-fan rays."""
    for h in normal_lines(generators, rank):
        for ray in (h, tuple(-s for s in h)):
            value = F(0)
            for v, bound in zip(generators, bounds):
                q = dot(ray, v)
                if q:
                    end = bound.hi if q > 0 else bound.lo
                    if end is None:
                        break
                    value += q * end
            else:
                yield list(ray), value


def add_bounds(inequalities, coefficients, bound):
    if bound.hi is not None:
        inequalities.append((coefficients, bound.hi))
    if bound.lo is not None:
        inequalities.append(([-a for a in coefficients], -bound.lo))


class RankLimitExceeded(ValueError):
    """The local block rank is outside the requested parameter bound."""


def local_range(local, row_bounds, col_bounds, parent_row=None, parent_col=None):
    # Separate a parent variable before forming the span of the residual generators.
    n = len(local[0])
    others = [j for j in range(n) if j != parent_col]
    residual = [[row[j] for j in others] for row in local]
    v = [residual[i] for i in independent_rows(residual)]
    s = len(v)
    generators = [[row[j] for row in v] for j in range(len(others))]
    pivots = independent_rows(generators)
    pivot_rows = [generators[j] for j in pivots]
    loads = [solve_square(pivot_rows, [row[j] for j in pivots]) for row in residual]
    assert all(a is not None for a in loads)
    inequalities = list(box_image(generators, [col_bounds[j] for j in others], s))
    if parent_col is not None:
        inequalities = [(h + [F(0)], rhs) for h, rhs in inequalities]
        loads = [h + [row[parent_col]] for h, row in zip(loads, local)]
        objective = [F(0)] * s + [F(1)]
        add_bounds(inequalities, objective, col_bounds[parent_col])
    else:
        objective = loads[parent_row]
    for i, (h, bound) in enumerate(zip(loads, row_bounds)):
        if i != parent_row:
            add_bounds(inequalities, h, bound)
    return range_of_linear_form(inequalities, objective)


class IntervalLP:
    """Range queries on a fixed matrix with row-load and variable intervals."""

    def __init__(self, matrix, rank_limit):
        if not matrix or not matrix[0] or any(len(row) != len(matrix[0]) for row in matrix):
            raise ValueError("expected a nonempty rectangular matrix")
        self.matrix = [list(map(F, row)) for row in matrix]
        self.m, self.n = len(matrix), len(matrix[0])
        self.adj = [[] for _ in range(self.m + self.n)]
        self.blocks = {}
        self.ranks = []
        for edges in support_blocks(self.matrix):
            rows = sorted({i for i, _ in edges})
            cols = sorted({j for _, j in edges})
            local = [[self.matrix[i][j] for j in cols] for i in rows]
            rank = len(independent_rows(local))
            if rank > rank_limit:
                raise RankLimitExceeded(f"block rank {rank} exceeds parameter {rank_limit}")
            self.ranks.append(rank)
            block = len(self.adj)
            self.blocks[block] = rows, cols, local
            self.adj.append(rows + [self.m + j for j in cols])
            for u in self.adj[block]:
                self.adj[u].append(block)

    def query(self, row_bounds, col_bounds, target):
        """target is a row i or column m+j; None as the result means infeasible."""
        if len(row_bounds) != self.m or len(col_bounds) != self.n or not 0 <= target < self.m + self.n:
            raise ValueError("bounds or target disagree with the matrix dimensions")
        if any(b.lo is not None and b.hi is not None and b.lo > b.hi for b in row_bounds + col_bounds):
            return None
        parent, messages, result = {}, {}, None
        for root in [target] + list(range(self.m + self.n)):
            if root in parent:
                continue
            order, parent[root] = [root], root
            for u in order:
                for v in self.adj[u]:
                    if v not in parent:
                        parent[v] = u
                        order.append(v)
            for u in reversed(order):
                children = [messages[v] for v in self.adj[u] if v != parent[u]]
                if u in self.blocks:
                    rows, cols, local = self.blocks[u]
                    up = parent[u]
                    rb = [FREE if i == up else messages[i] for i in rows]
                    cb = [FREE if self.m + j == up else messages[self.m + j] for j in cols]
                    edge = ({"parent_row": rows.index(up)} if up < self.m else
                            {"parent_col": cols.index(up - self.m)})
                    msg = local_range(local, rb, cb, **edge)
                elif u < self.m:
                    load = interval_sum(children)
                    msg = (intersect([row_bounds[u], load]) if u == root else
                           difference(row_bounds[u], load))
                else:
                    msg = intersect([col_bounds[u - self.m]] + children)
                if msg is None:
                    return None
                messages[u] = msg
            if root == target:
                result = messages[root]
        return result

    def standard_lp(self, rhs, witness=True):
        """Last row is c, preceding rows are A; return status, value, point and optional ray."""
        rows = [point(b) for b in rhs] + [FREE]
        cols = [NONNEG] * self.n
        objective_row = self.m - 1
        answer = self.query(rows, cols, objective_row)
        if answer is None:
            return "infeasible", None, None, None

        def lex_point(rb):
            cb = cols.copy()
            for j in range(self.n):
                interval = self.query(rb, cb, self.m + j)
                assert interval is not None and interval.lo is not None
                cb[j] = point(interval.lo)
            return [b.lo for b in cb]

        if answer.lo is None:
            x = lex_point(rows) if witness else None
            ray = lex_point([point(0)] * objective_row + [point(-1)]) if witness else None
            return "unbounded", None, x, ray
        rows[-1] = point(answer.lo)
        return "optimal", answer.lo, lex_point(rows) if witness else None, None

    def infeasible_multipliers(self, row_bounds, col_bounds):
        """A normalized Farkas certificate by dropping individual bound sides in the same forest."""
        all_bounds = row_bounds + col_bounds
        sides = [(i, s, value) for i, b in enumerate(all_bounds)
                 for s, value in ((-1, b.lo), (1, b.hi)) if value is not None]
        if self.query(row_bounds, col_bounds, 0) is not None:
            raise ValueError("expected an infeasible system")
        active = set(range(len(sides)))
        for pos in range(len(sides)):
            active.remove(pos)
            both = [[None, None] for _ in all_bounds]
            for k in active:
                i, s, value = sides[k]
                both[i][0 if s == -1 else 1] = value
            trial = [Interval(lo, hi) for lo, hi in both]
            if self.query(trial[:self.m], trial[self.m:], 0) is not None:
                active.add(pos)
        irreducible = [sides[k] for k in sorted(active)]
        lhs, rhs = [], []
        for i, s, value in irreducible:
            row = self.matrix[i] if i < self.m else [int(self.m + j == i) for j in range(self.n)]
            lhs.append([s * v for v in row])
            rhs.append(s * value)
        equations = list(map(list, zip(*lhs))) + [rhs]
        selected = independent_rows(equations)
        assert len(selected) == len(irreducible)
        weights = solve_square([equations[j] for j in selected], [-(j == self.n) for j in selected])
        assert all(w > 0 for w in weights) and dot(rhs, weights) == -1
        assert all(dot(eq, weights) == 0 for eq in equations[:-1])
        multipliers = [F(0)] * len(all_bounds)
        for (i, s, _), w in zip(irreducible, weights):
            multipliers[i] += s * w
        return multipliers[:self.m], multipliers[self.m:]

    def farkas(self, rhs):
        rows = [point(b) for b in rhs] + [FREE]
        y, _ = self.infeasible_multipliers(rows, [NONNEG] * self.n)
        return y[:-1]

    def optimal_dual(self, x):
        rows = [point(0)] * (self.m - 1) + [point(-1)]
        cols = [NONNEG if t == 0 else FREE for t in x]
        y, _ = self.infeasible_multipliers(rows, cols)
        assert y[-1] == 1
        return [-t for t in y[:-1]]


def check_standard(matrix, rhs, limit, counts):
    p = IntervalLP(matrix, limit)
    status, value, x, ray = p.standard_lp(rhs)
    a, c = matrix[:-1], matrix[-1]
    bordered = [list(row) + [b] for row, b in zip(a, rhs)] + [list(c) + [0]]
    chosen, expected, profiles = lp_profiles(bordered)
    assert status == expected
    if x is not None:
        assert all(t >= 0 for t in x) and [dot(row, x) for row in a] == list(rhs)
    if status == "optimal":
        reference = []
        for basis in profiles:
            tab = basis_tableau([bordered[i] for i in chosen], basis)
            xb = [row[-1] for row in tab]
            if all(z >= 0 for z in xb):
                reference.append(dot(xb, [c[j] for j in basis]))
        assert value == min(reference) == dot(c, x)
        dual = p.optimal_dual(x)
        assert dot(dual, rhs) == value and all(dot(dual, col) <= h for col, h in zip(zip(*a), c))
    if status == "infeasible":
        y = p.farkas(rhs)
        assert dot(y, rhs) == -1 and all(dot(y, col) >= 0 for col in zip(*a))
    if ray is not None:
        assert all(t >= 0 for t in ray) and all(dot(row, ray) == 0 for row in a)
        assert dot(c, ray) == -1
    counts[status] = counts.get(status, 0) + 1
    return p


def main():
    counts, rng = {}, Random(1515)
    rank3 = [[1, 1, 1], [1, 2, 4], [1, 3, 9]]
    p = check_standard(rank3, [2**320 + 1, 2**320 + 4], 3, counts)
    assert p.ranks == [3]
    rank4 = [[1, 1, 1, 1], [1, 2, 3, 4], [1, 4, 9, 16], [1, 8, 27, 64]]
    assert check_standard(rank4, [10, 30, 100], 4, counts).ranks == [4]
    glued = [[1, 1, 1, 0, 0], [1, 2, 4, 0, 0], [1, 3, 9, 1, 1],
             [0, 0, 0, 1, 2], [0, 0, 0, 0, -3]]
    assert sorted(check_standard(glued, [6, 17, 43, 14], 3, counts).ranks) == [1, 2, 3]
    check_standard(glued, [-1, 17, 43, 14], 3, counts)
    check_standard([[1, -1], [-1, -1]], [1], 2, counts)
    check_standard([[1, 0], [0, 0], [0, 1]], [1, 1], 2, counts)
    check_standard([[0, 0], [0, 0]], [0], 0, counts)
    for _ in range(45):
        matrix = [[rng.randrange(-2, 3) for _ in range(3)] for _ in range(3)]
        rhs = [rng.randrange(-4, 5) for _ in range(2)]
        check_standard(matrix, rhs, 3, counts)
    try:
        IntervalLP(rank4, 3)
    except RankLimitExceeded:
        pass
    else:
        raise AssertionError("expected a rank-parameter error")

    p = IntervalLP([[1, -1], [1, 1]], 2)
    # Free, upper-bounded, fixed, one-sided and contradictory one-dimensional projections.
    assert p.query([point(0), FREE], [FREE, FREE], 1) == FREE
    assert p.query([point(0), FREE], [Interval(None, F(2)), FREE], 1) == Interval(None, F(4))
    assert p.query([point(0), FREE], [point(3), NONNEG], 1) == point(6)
    assert p.query([point(0), FREE], [point(-1), NONNEG], 1) is None
    assert p.query([point(7), FREE], [NONNEG, point(0)], p.m) == point(7)
    arbitrary = 0
    for _ in range(100):
        matrix = [[rng.randrange(-2, 3) if rng.random() < 0.65 else 0 for _ in range(3)] for _ in range(3)]
        model = IntervalLP(matrix, 3)
        bounds = [FREE, NONNEG, point(0), point(1), Interval(None, F(-2)), Interval(F(-1), F(3))]
        rb = [rng.choice(bounds) for _ in range(model.m)]
        cb = [rng.choice(bounds) for _ in range(model.n)]
        rows = matrix + [[int(i == j) for j in range(model.n)] for i in range(model.n)]
        inequalities = []
        for row, bound in zip(rows, rb + cb):
            add_bounds(inequalities, row, bound)
        for target, objective in enumerate(rows):
            assert model.query(rb, cb, target) == range_of_linear_form(inequalities, objective)
            arbitrary += 1
    print("full original LP checks:", counts)
    print("arbitrary-bound projections versus the direct whole-matrix check:", arbitrary)
    print("dense ranks 3/4, row and column cut vertices, 320-bit RHS, free and fixed ranges passed")


if __name__ == "__main__":
    main()
