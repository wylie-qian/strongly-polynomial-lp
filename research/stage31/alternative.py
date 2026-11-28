"""Exact reference checks for affine separation with a short LP core."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage17.check_compress import lll
from research.stage28.univariate import certificate_systems, short_solution


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def unit(i, n):
    return tuple(int(i == j) for j in range(n))


def scale(a, multiplier):
    return tuple(multiplier * x for x in a)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def sign(value):
    return (value > 0) - (value < 0)


def evaluate(form, point):
    return dot(form[:-1], point) + form[-1]


def mix(rows, weights, width):
    return tuple(sum(w * row[j] for row, w in zip(rows, weights, strict=True)) for j in range(width))


def affine_space(equations, width):
    """Describe the common zero set of affine forms by an origin and basis."""
    rows = [list(map(F, row)) for row in equations]
    pivots = []
    for col in range(width):
        j = len(pivots)
        i = next((i for i in range(j, len(rows)) if rows[i][col]), None)
        if i is None:
            continue
        rows[j], rows[i] = rows[i], rows[j]
        rows[j] = scale(rows[j], 1 / rows[j][col])
        for i, row in enumerate(rows):
            if i != j and row[col]:
                rows[i] = add(row, scale(rows[j], -row[col]))
        pivots.append(col)
    if any(row[-1] for row in rows[len(pivots):]):
        return None
    origin = [F(0)] * width
    for i, col in enumerate(pivots):
        origin[col] = -rows[i][-1]
    basis = []
    for j in range(width):
        if j not in pivots:
            vector = list(unit(j, width))
            for i, col in enumerate(pivots):
                vector[col] = -rows[i][j]
            basis.append(tuple(vector))
    return tuple(origin), tuple(basis)


def restrict(form, space):
    origin, basis = space
    return tuple(dot(form[:-1], vector) for vector in basis) + (evaluate(form, origin),)


def unique_system(rows, rhs, width):
    space = affine_space([(*row, -b) for row, b in zip(rows, rhs, strict=True)], width)
    return space[0] if space is not None and not space[1] else None


def conic_solutions(vectors, target):
    """Finite reference oracle using independent supports."""
    for size in range(min(len(vectors), len(target)) + 1):
        for indices in combinations(range(len(vectors)), size):
            rows = tuple(tuple(vectors[j][i] for j in indices) for i in range(len(target)))
            weights = unique_system(rows, target, size)
            if weights is not None and all(w >= 0 for w in weights):
                yield tuple((i, w) for i, w in zip(indices, weights, strict=True) if w)


def point_in_polyhedron(rows, dimension, equations=()):
    # The closest feasible point to the affine origin is the closest point
    # on the equalities plus some independent active inequalities.
    for size in range(min(len(rows), dimension) + 1):
        for active in combinations(rows, size):
            space = affine_space(equations + active, dimension)
            if space is None:
                continue
            origin, basis = space
            gram = tuple(tuple(dot(v, w) for w in basis) for v in basis)
            rhs = tuple(-dot(v, origin) for v in basis)
            position = unique_system(gram, rhs, len(basis))
            point = add(origin, mix(basis, position, dimension))
            if all(evaluate(row, point) >= 0 for row in rows):
                return point
    return None


@dataclass(frozen=True)
class Cut:
    form: tuple
    kind: str = "side"
    multiplier: tuple = ()


@dataclass(frozen=True)
class Result:
    status: str
    point: tuple = ()
    value: F = F(0)
    proof: tuple = ()


def explicit(cuts, space, goal):
    """Solve a small explicit LP, retaining a sparse nonnegative proof."""
    origin, basis = space
    n = len(basis)
    rows = tuple(restrict(cut.form, space) for cut in cuts)
    objective = restrict(goal, space)
    sample = point_in_polyhedron(rows, n)
    if sample is None:
        weights = next(conic_solutions(rows, (0,) * n + (-1,)))
        return Result("infeasible", proof=tuple((cuts[i], w) for i, w in weights))
    if not any(objective[:-1]):
        return Result("optimal", add(origin, mix(basis, sample, len(origin))), objective[-1])
    best = None
    for combination in conic_solutions(tuple(row[:-1] for row in rows), objective[:-1]):
        bound = objective[-1] - sum(w * rows[i][-1] for i, w in combination)
        if best is None or bound > best[0]:
            best = bound, combination
    if best is None:
        return Result("unbounded")
    value, proof = best
    equality = (*objective[:-1], objective[-1] - value)
    sample = point_in_polyhedron(rows, n, (equality,))
    assert sample is not None
    return Result("optimal", add(origin, mix(basis, sample, len(origin))), value,
                  tuple((cuts[i], w) for i, w in proof))


def search(separator, goal, stats, equations=()):
    """Symbolically execute a separator on an affine slice, with proof rows."""
    width = len(goal) - 1
    space = affine_space(equations, width)
    cuts = {}
    incumbent = None
    stats["slices"] += 1
    oracle = separator()
    answer = None
    while True:
        try:
            comparison = oracle.send(answer)
        except StopIteration as finished:
            if finished.value is not None:
                cuts[finished.value] = None
            current = explicit(tuple(cuts), space, goal)
            if incumbent is not None and current.status == "optimal" and current.value == incumbent.value:
                return Result("optimal", incumbent.point, incumbent.value, current.proof)
            return current
        local = restrict(comparison, space)
        if not any(local[:-1]):
            answer = sign(local[-1])
            continue
        child = search(separator, goal, stats, equations + (comparison,))
        if child.status == "unbounded":
            return child
        cuts.update((cut, None) for cut, _ in child.proof)
        if child.status == "optimal" and (incumbent is None or child.value < incumbent.value):
            incumbent = child
        current = explicit(tuple(cuts), space, goal)
        if current.status == "infeasible":
            return current
        if incumbent is not None and current.status == "optimal" and current.value >= incumbent.value:
            return Result("optimal", incumbent.point, incumbent.value, current.proof)
        if current.status == "optimal":
            sample = current.point
        else:
            bound = incumbent.value - 1 if incumbent is not None else 0
            threshold = Cut((*scale(goal[:-1], -1), bound - goal[-1]))
            sample = explicit(tuple(cuts) + (threshold,), space, (0,) * (width + 1)).point
            assert len(sample) == width
        answer = sign(evaluate(comparison, sample))
        assert answer


def floor_grid(scale_factor, maximum):
    low, high = -maximum * scale_factor, maximum * scale_factor + 1
    while high - low > 1:
        middle = (low + high) // 2
        if (yield middle) >= 0:
            low = middle
        else:
            high = middle
    return low


def drive(generator, point=()):
    answer = None
    while True:
        try:
            query = generator.send(answer)
        except StopIteration as result:
            return result.value
        answer = sign(evaluate(query, point))


def bounded_rational(value, cap):
    if value < -cap or value > cap:
        return None
    precision = 8 * cap * cap
    query = floor_grid(precision, cap)
    answer = None
    while True:
        try:
            integer = query.send(answer)
        except StopIteration as result:
            middle = F(2 * result.value + 1, 2 * precision)
            candidate = middle.limit_denominator(cap)
            return candidate if abs(candidate.numerator) <= cap and candidate == value else None
        answer = sign(value - F(integer, precision))


def frank_tardos(forms, limit):
    """Peeling with affine sign queries and exact short-lattice reduction."""
    d = len(forms)
    cap = 1 << (d * (d + 1) + (d + 1) * (4 * limit - 1).bit_length())
    precision = 1 << ((4 * cap * limit - 1).bit_length())
    remainder = list(forms)
    digits = []
    for _ in range(d):
        magnitudes = []
        for form in remainder:
            direction = yield form
            magnitudes.append(scale(form, direction))
        maximum = magnitudes[0]
        for form in magnitudes[1:]:
            if (yield add(form, scale(maximum, -1))) > 0:
                maximum = form
        if (yield maximum) == 0:
            break
        approximations = []
        for form in remainder:
            query = floor_grid(precision, 1)
            answer = None
            while True:
                try:
                    trial = query.send(answer)
                except StopIteration as result:
                    approximations.append(result.value)
                    break
                answer = yield add(scale(form, precision), scale(maximum, -trial))
        lattice = [scale(unit(i, d + 1), precision) for i in range(d)]
        lattice.append((*approximations, precision // cap))
        reduced, _ = lll(lattice)
        first = scale(reduced[0], sign(reduced[0][-1]))
        q = first[-1] // (precision // cap)
        assert 1 <= q <= cap
        digit = tuple((q * a - b) // precision for a, b in zip(approximations, first[:-1], strict=True))
        digits.append(digit)
        remainder = [add(form, scale(maximum, F(-z, q))) for form, z in zip(remainder, digit, strict=True)]
    base = 2 * cap * limit + 1
    return mix(digits, [base**j for j in reversed(range(len(digits)))], d)


class ShortCore:
    def __init__(self, matrix, cost):
        self.m, self.n = len(matrix), len(cost)
        self.cost = cost
        self.matrix = matrix
        selected = []
        dependencies = []
        for i, row in enumerate(matrix):
            transposed = tuple(tuple(matrix[j][col] for j in selected) for col in range(self.n))
            weights = unique_system(transposed, row, len(selected))
            if weights is None:
                selected.append(i)
            else:
                multipliers = [F(0)] * self.m
                multipliers[i] = F(1)
                for j, w in zip(selected, weights, strict=True):
                    multipliers[j] = -w
                dependencies.append(tuple(multipliers))
        self.selected = tuple(selected)
        self.dependencies = tuple(dependencies)
        self.rows = tuple(matrix[j] for j in selected)
        self.rank = len(selected)
        self.cols = tuple(tuple(row[j] for row in self.rows) for j in range(self.n))
        self.dual_cuts = tuple(Cut((*col, 0)) for col in self.cols)
        eye = tuple(unit(i, self.rank) for i in range(self.rank))
        self.dual_cuts += tuple(Cut((*scale(e, direction), 1)) for e in eye for direction in (-1, 1))
        self.bases = []
        for indices in combinations(range(self.n), self.rank):
            square = tuple(tuple(row[j] for j in indices) for row in self.rows)
            transposed = tuple(self.cols[j] for j in indices)
            dual = unique_system(transposed, tuple(cost[j] for j in indices), self.rank)
            if dual is not None and all(dot(col, dual) <= c for col, c in zip(self.cols, cost, strict=True)):
                self.bases.append((indices, square, dual))

    def lift(self, partial):
        vector = [F(0)] * self.m
        for i, value in zip(self.selected, partial, strict=True):
            vector[i] = value
        return tuple(vector)

    def recession(self):
        candidates = tuple(conic_solutions(tuple((*col, 1) for col in self.cols), (0,) * self.rank + (1,)))
        for support in candidates:
            direction = [F(0)] * self.n
            for j, weight in support:
                direction[j] = weight
            if dot(direction, self.cost) < 0:
                return tuple(direction)
        return None

    def fast_basis(self, rhs, limit):
        """Tiny exact LP on the compressed RHS and fixed core."""
        short_rhs = yield from frank_tardos(rhs, limit)
        for indices, square, dual in self.bases:
            candidate = unique_system(square, short_rhs, self.rank)
            if candidate is not None and all(x >= 0 for x in candidate):
                return indices, square, dual
        return None

    def affine_basis(self, rhs, width):
        for indices, square, dual in self.bases:
            inverse_columns = tuple(unique_system(square, unit(i, self.rank), self.rank) for i in range(self.rank))
            for row in zip(*inverse_columns):
                if (yield mix(rhs, row, width)) < 0:
                    break
            else:
                return indices, square, dual
        return None

    def separate(self, rhs, side_cuts, cost_slack=None, report_value=False, compression_limit=None):
        for cut in side_cuts:
            if (yield cut.form) < 0:
                return cut
        width = len(rhs[0])
        for multiplier in self.dependencies:
            term = mix(rhs, multiplier, width)
            direction = yield term
            if direction:
                return Cut(scale(term, -direction), "cone", scale(multiplier, -direction))
        reduced_rhs = tuple(rhs[j] for j in self.selected)
        if compression_limit is None:
            basis = yield from self.affine_basis(reduced_rhs, width)
        else:
            basis = yield from self.fast_basis(reduced_rhs, compression_limit)
        if basis is not None:
            if cost_slack is not None:
                term = add(cost_slack, scale(mix(reduced_rhs, basis[2], width), -1))
                if report_value or (yield term) < 0:
                    return Cut(term, "value", self.lift(basis[2]))
            return None
        # The reference ranks are small. Enumerate fixed extreme certificates
        # to exercise affine comparisons without running a full bit LP at each leaf.
        for active in combinations(self.dual_cuts, self.rank):
            solution = unique_system(tuple(cut.form[:-1] for cut in active),
                                     tuple(-cut.form[-1] for cut in active), self.rank)
            if solution is not None and all(evaluate(cut.form, solution) >= 0 for cut in self.dual_cuts):
                term = mix(reduced_rhs, solution, width)
                if (yield term) < 0:
                    return Cut(term, "cone", self.lift(solution))
        raise AssertionError("missing basis or Farkas vector")

    def primal(self, rhs):
        reduced_rhs = tuple(rhs[j] for j in self.selected)
        for indices, square, _ in self.bases:
            values = unique_system(square, reduced_rhs, self.rank)
            if values is not None and all(x >= 0 for x in values):
                out = [F(0)] * self.n
                for j, value in zip(indices, values, strict=True):
                    out[j] = value
                assert tuple(dot(row, out) for row in self.matrix) == rhs
                return tuple(out)
        raise AssertionError("missing core solution")


def solve_lp(matrix, rhs, cost, cap, stats, compression_limit=None):
    columns = tuple(zip(*matrix))
    short_columns, wide_columns, short_indices, wide_indices = [], [], [], []
    for j, col in enumerate(columns):
        short = tuple(bounded_rational(v, cap) for v in col)
        if any(v is None for v in short):
            wide_columns.append(col)
            wide_indices.append(j)
        else:
            short_columns.append(short)
            short_indices.append(j)
    core_matrix = tuple(tuple(col[i] for col in short_columns) for i in range(len(rhs)))
    wide_matrix = tuple(tuple(col[i] for col in wide_columns) for i in range(len(rhs)))
    k = len(wide_columns)
    short_cost = tuple(cost[j] for j in short_indices)
    wide_cost = tuple(cost[j] for j in wide_indices)
    sides = tuple(Cut((*unit(j, k), 0)) for j in range(k))
    stats["wide_columns"] += k

    def rhs_forms(demand):
        return tuple((*scale(row, -1), v) for row, v in zip(wide_matrix, demand, strict=True))

    def primal(core, y, demand):
        residual = tuple(evaluate(row, y) for row in rhs_forms(demand))
        out = [F(0)] * len(cost)
        for j, value in zip(short_indices, core.primal(residual), strict=True):
            out[j] = value
        for j, value in zip(wide_indices, y, strict=True):
            out[j] = value
        return tuple(out)

    def aggregate(proof, kind):
        terms = tuple((cut.multiplier, weight) for cut, weight in proof if cut.kind == kind)
        return mix([row for row, _ in terms], [w for _, w in terms], len(rhs))

    feasibility = ShortCore(core_matrix, (0,) * len(short_indices))
    initial = search(lambda: feasibility.separate(rhs_forms(rhs), sides, compression_limit=compression_limit),
                     (0,) * (k + 1), stats)
    if initial.status == "infeasible":
        w = aggregate(initial.proof, "cone")
        assert dot(rhs, w) < 0 and all(dot(col, w) >= 0 for col in columns)
        return "infeasible", w
    feasible_point = primal(feasibility, initial.point, rhs)
    core = ShortCore(core_matrix, short_cost)
    ray = core.recession()
    if ray is not None:
        direction = [F(0)] * len(cost)
        for j, value in zip(short_indices, ray, strict=True):
            direction[j] = value
        assert all(dot(row, direction) == 0 for row in matrix) and dot(cost, direction) < 0
        return "unbounded", feasible_point, tuple(direction)

    zeros = (0,) * len(rhs)
    negative_ray = search(lambda: core.separate(rhs_forms(zeros), sides, (*scale(wide_cost, -1), -1),
                                                compression_limit=compression_limit),
                          (0,) * (k + 1), stats)
    if negative_ray.status == "optimal":
        direction = primal(core, negative_ray.point, zeros)
        assert min(direction) >= 0 and dot(cost, direction) <= -1
        return "unbounded", feasible_point, direction

    epigraph_rhs = tuple((*form[:-1], 0, form[-1]) for form in rhs_forms(rhs))
    epigraph_sides = tuple(Cut((*cut.form[:-1], 0, cut.form[-1])) for cut in sides)
    objective = (0,) * k + (1, 0)
    optimum = search(lambda: core.separate(epigraph_rhs, epigraph_sides,
                                           (*scale(wide_cost, -1), 1, 0), report_value=True,
                                           compression_limit=compression_limit),
                     objective, stats)
    assert optimum.status == "optimal"
    x = primal(core, optimum.point[:-1], rhs)
    w = add(aggregate(optimum.proof, "value"), scale(aggregate(optimum.proof, "cone"), -1))
    assert min(x) >= 0 and dot(cost, x) == dot(rhs, w) == optimum.value
    assert all(dot(col, w) <= c for col, c in zip(columns, cost, strict=True))
    return "optimal", x, w


def strictly_complementary(matrix, rhs, cost, point, dual, cap):
    columns = tuple(zip(*matrix))
    slack = tuple(c - dot(col, dual) for col, c in zip(columns, cost, strict=True))
    tight = tuple(i for i, value in enumerate(slack) if value == 0)
    restricted = tuple(tuple(row[i] for i in tight) for row in matrix)
    primal_witnesses, dual_witnesses = [point], [dual]
    for j in range(len(tight)):
        objective = scale(unit(j, len(tight)), -1)
        status, first, second = solve_lp(restricted, rhs, objective, cap, Counter())
        if status == "unbounded" or first[j] > 0:
            witness = add(first, second) if status == "unbounded" else first
            lifted = [F(0)] * len(cost)
            for i, value in zip(tight, witness, strict=True):
                lifted[i] = value
            primal_witnesses.append(tuple(lifted))
            continue
        assert status == "optimal" and dot(rhs, second) == 0
        ratios = [F(1)]
        for col, value in zip(columns, slack, strict=True):
            derivative = dot(col, second)
            if value > 0 and derivative > 0:
                ratios.append(value / (2 * derivative))
        dual_witnesses.append(add(dual, scale(second, min(ratios))))
    x = mix(primal_witnesses, [F(1, len(primal_witnesses))] * len(primal_witnesses), len(cost))
    y = mix(dual_witnesses, [F(1, len(dual_witnesses))] * len(dual_witnesses), len(rhs))
    s = tuple(c - dot(col, y) for col, c in zip(columns, cost, strict=True))
    assert tuple(dot(row, x) for row in matrix) == rhs and dot(cost, x) == dot(rhs, y)
    assert all(a >= 0 and b >= 0 and a * b == 0 and a + b > 0 for a, b in zip(x, s, strict=True))
    return x, y, s


def goldfarb_cuts(d):
    """Check homogeneous interface witnesses and strictly exposing functionals."""
    epsilon, gamma = F(1, 4), F(1, 32)
    inequalities = []
    for i in range(d):
        for direction in (-1, 1):
            row = list(scale(unit(i, d), direction))
            if i >= 1:
                row[i - 1] = epsilon
            if i >= 2:
                row[i - 2] = -epsilon * gamma
            inequalities.append((tuple(row), int(direction == 1)))
    interface = [row + scale(row, -1) + unit(i, 2 * d) + (-bound,)
                 for i, (row, bound) in enumerate(inequalities)]
    for i in (d - 2, d - 1):
        axis = unit(i, d)
        interface.append(axis + scale(axis, -1) + (0,) * (2 * d + 1))
    interface.append((0,) * (4 * d) + (1,))
    for j in (d - 2, d - 1, 4 * d):
        free_coefficients = list(unit(j, 4 * d + 1))
        for i, row in enumerate(interface[:2 * d]):
            free_coefficients[2 * d + i] = -row[j]
        target = 0 if j == d - 2 else 1 if j == d - 1 else 2
        assert tuple(dot(row, free_coefficients) for row in interface) == (0,) * (2 * d) + unit(target, 3)
    labels = []
    for choices in product((-1, 1), repeat=d):
        point, normals, bounds = [], [], []
        for i, choice in enumerate(choices):
            normal = [F(0)] * d
            normal[i] = choice
            if i >= 1:
                normal[i - 1] = epsilon
            if i >= 2:
                normal[i - 2] = -epsilon * gamma
            rhs = int(choice == 1)
            point.append((rhs - dot(normal[:i], point)) / choice)
            normals.append(tuple(normal))
            bounds.append(rhs)
        g = tuple(tuple(row) for row in normals)
        # Both signed inequalities hold, and each selected row is tight.
        assert tuple(dot(row, point) for row in g) == tuple(bounds)
        assert all(dot(add(row, scale(unit(i, d), -2 * choices[i])), point) < 1 - bounds[i]
                   for i, row in enumerate(g))
        weights = [F(1), F(2) / epsilon]
        for i in range(d - 2):
            weights.append((epsilon * weights[i + 1] + choices[i] * weights[i]) / (epsilon * gamma))
        exposure = mix(g, weights, d)
        assert all(w > 0 for w in weights) and not any(exposure[:-2])
        lifted = tuple(max(0, x) for x in point) + tuple(max(0, -x) for x in point)
        lifted += tuple(bound - dot(row, point) for row, bound in inequalities) + (1,)
        assert min(lifted) >= 0
        assert tuple(dot(row, lifted) for row in interface) == (0,) * (2 * d) + (*point[-2:], 1)
        labels.append((tuple(point[-2:]), exposure[-2:]))
    assert len({p for p, _ in labels}) == 2**d
    for point, coeff in labels:
        assert all(dot(coeff, point) > dot(coeff, other) for other, _ in labels if other != point)
    return len(labels)


def checks():
    stats = Counter()
    gap = F(1, 2**715 + 39)
    huge = F(2**930 + 15, 29)
    assert bounded_rational(F(3, 7), 8) == F(3, 7)
    assert bounded_rational(F(3, 7) + gap, 8) is None
    examples = (
        (((1, 0, -1), (0, 1, -1)), (1, 1), (2, 3, 1), "optimal"),
        (((1, 0, huge, 0), (0, 1, 0, 1 + gap)), (1, 2), (2, 3, -huge, 1), "optimal"),
        (((1, 0, 1, huge), (0, 0, 0, -gap)), (0, gap), (0, 1, 0, 0), "infeasible"),
        (((1, 0, -huge, 0), (0, 1, 0, 1 + gap)), (2, 3), (1, 2, -2 * huge, 1), "unbounded"),
        (((1, 0, -1, huge), (0, 1, 0, 1 + gap)), (2, 3), (0, 2, -gap, 1), "unbounded"),
        (((1, 1, 0, huge), (2, 2, 0, 2 * huge)), (3, 6), (0, 0, 0, 0), "optimal"),
    )
    for matrix, rhs, cost, status in examples:
        result = solve_lp(matrix, rhs, cost, 8, stats)
        assert result[0] == status, result
        stats[status] += 1

    compressed_stats = Counter()
    result = solve_lp(((1, huge),), (1,), (2, -1), 8, compressed_stats, compression_limit=32)
    assert result == ("optimal", (0, 1 / huge), (-1 / huge,))
    stats["compressed_slices"] = compressed_stats["slices"]

    degenerate = ((1, 1, 0, huge), (0, 0, 1, 0)), (1, 0), (1, 1, 0, huge)
    status, point, dual = solve_lp(*degenerate, 8, Counter())
    assert status == "optimal" and dual[1] == 0
    x, _, slack = strictly_complementary(*degenerate, point, dual, 8)
    assert x[0] > 0 and x[1] > 0 and slack[2] > 0 and x[3] > 0
    stats["strict_complementarity_checks"] = 1

    for weights in ((huge, huge * 2 + gap, gap), (F(1), F(3, 7), F(-2, 7)),
                    (F(0), huge, -huge), (gap, 1 + gap, 1)):
        short = drive(frank_tardos(tuple((v,) for v in weights), 7))
        for test in product(range(-4, 5), repeat=3):
            if sum(map(abs, test)) <= 7:
                assert sign(dot(test, weights)) == sign(dot(test, short))
                stats["compressed_signs"] += 1

    core = ShortCore(((1, 0, 1), (0, 1, 1)), (2, 3, 1))
    for residual in ((gap, huge), (huge, gap), (gap, -gap), (F(0), F(0))):
        witness = drive(core.fast_basis(tuple((value,) for value in residual), 32))
        assert (witness is None) == any(value < 0 for value in residual)
        if witness is not None:
            indices, square, dual = witness
            values = unique_system(square, residual, core.rank)
            assert min(values) >= 0
            assert dot(tuple(core.cost[j] for j in indices), values) == dot(residual, dual)
        stats["compressed_basis_checks"] += 1

    stats["goldfarb_rays"] = {d: goldfarb_cuts(d) for d in range(3, 9)}
    random = Random(31006)
    comparison = Counter()
    long = F(2**41 + 13, 2**35 + 17)
    for _ in range(72):
        rows = random.randint(1, 3)
        core = random.randint(1, 4)
        extras = random.randint(0, 2)
        matrix = tuple(tuple(random.randint(-2, 2) for _ in range(core))
                       + tuple(random.randint(-2, 2) * long for _ in range(extras)) for _ in range(rows))
        rhs = tuple(F(random.randint(-3, 3), random.choice((1, 1, 13))) for _ in range(rows))
        cost = tuple(F(random.randint(-2, 2), random.choice((1, 1, 19))) for _ in range(core + extras))
        expected = next(status for status, candidate, target in certificate_systems(matrix, rhs, cost)
                        if short_solution(candidate, target) is not None)
        observed = solve_lp(matrix, rhs, cost, 8, Counter())[0]
        assert observed == expected
        comparison[observed] += 1
    stats["independent_status_checks"] = dict(comparison)
    return dict(stats)


if __name__ == "__main__":
    print(json.dumps(checks(), sort_keys=True))
