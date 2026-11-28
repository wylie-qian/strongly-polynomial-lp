"""Exact checks for recovering an original certificate from one all-side call."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import prod
from pathlib import Path
from random import Random
import json
import sys


ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'research' / 'stage16'))

from check_lp import kernel, solve_equalities
from research.stage15.check_cactus import determinant, independent_rows
from research.stage25.calibration import scaled_log
from research.stage26.basis import bounded_chart, multiplicative_bounds, parameters, scaled_basis
from research.stage31.catalog import dot, feasible_point, mother
from research.stage31.rates import FLOW_SLACK, SIX_RATE, decimal9, strict_quota


@dataclass(frozen=True)
class System:
    matrix: tuple
    rhs: tuple
    variables: int

    def slack_basis(self):
        return mother(self.matrix, self.rhs, self.variables)


def alternatives(matrix, rhs, cost):
    """The three homogeneous alternatives are independent of which case holds."""
    m, n = len(rhs), len(cost)
    feasibility = System(tuple(matrix), tuple(rhs), n)
    recession = System((*matrix, tuple(-v for v in cost)), (0,) * m + (-1,), n)
    optimal_rows, optimal_rhs = [], []

    def add(row, bound=0):
        optimal_rows.append(tuple(row))
        optimal_rhs.append(bound)

    for i, (row, b) in enumerate(zip(matrix, rhs, strict=True)):
        add((*row, *(0,) * m, -b))
        add((*(0,) * n, *(-int(i == j) for j in range(m)), 0))
        add((*row, *(-int(i == j) for j in range(m)), -b), -1)
    equalities = [(*(0,) * n, *(row[j] for row in matrix), -cost[j]) for j in range(n)]
    equalities.append((*(-v for v in cost), *rhs, 0))
    for row in equalities:
        add(row)
        add(tuple(-value for value in row))
    add((*(0,) * (n + m), -1), -1)
    return feasibility, recession, System(tuple(optimal_rows), tuple(optimal_rhs), n + m + 1)


def pair_data(system):
    width = len(system.rhs) + 1
    positive = system.slack_basis()
    negative = kernel(positive, width)
    rows = [tuple(row) + (0,) * width for row in negative]
    rows.extend((0,) * width + tuple(row) for row in positive)
    anchor = (0,) * (width - 1) + (1,)
    return tuple(rows) + (anchor * 2,), (0,) * width + (1,), width


def product_data(systems):
    blocks = [pair_data(system) for system in systems]
    width = sum(2 * size for _, _, size in blocks)
    rows, rhs = [], []
    offset = 0
    for local, bounds, size in blocks:
        for row, bound in zip(local, bounds, strict=True):
            rows.append((0,) * offset + row + (0,) * (width - offset - 2 * size))
            rhs.append(bound)
        offset += 2 * size
    return tuple(rows), tuple(rhs), width


def support_solution(rows, rhs, width, support):
    """Only the coordinate labels and original equations enter this backsolve."""
    if len(independent_rows([tuple(row[j] for row in rows) for j in support])) != len(support):
        return None
    restricted = [tuple(row[j] for j in support) for row in rows]
    independent = independent_rows(restricted)
    values = solve_equalities([restricted[i] for i in independent], [rhs[i] for i in independent],
                              len(support))
    if (any(a < 0 for a in values)
            or any(dot(row, values) != b for row, b in zip(restricted, rhs, strict=True))):
        return None
    result = [F(0)] * width
    for i, value in zip(support, values, strict=True):
        result[i] = value
    return tuple(result)


def reference_vertices(system):
    """Enumerate tiny normalized slices for reference. Recovery never enumerates."""
    slice_width = len(system.rhs) + 1
    positive = system.slack_basis()
    negative = kernel(positive, slice_width)
    anchor = (0,) * (slice_width - 1) + (1,)
    for offset, equations in ((0, negative), (slice_width, positive)):
        rows = tuple(equations) + (anchor,)
        rhs = (0,) * len(equations) + (1,)
        for size in range(1, min(len(rows), slice_width) + 1):
            for indices in combinations(range(slice_width - 1), size - 1):
                support = (*indices, slice_width - 1)
                value = support_solution(rows, rhs, slice_width, support)
                if value is not None and all(value[j] > 0 for j in support):
                    yield ((F(0),) * offset + value
                           + (F(0),) * (slice_width - offset))


def finite_epsilon(rows, rhs, width):
    entries = [F(value) for row in rows for value in row] + list(map(F, rhs))
    clear = prod(x.denominator for x in entries)
    scale = max(2, max(abs(int(x * clear)) for x in entries))
    height = (width * scale) ** width
    return F(1, 8 * height ** 3)


def reference_support(system, counters):
    rows, rhs, size = pair_data(system)
    width = 2 * size
    vertices = tuple(reference_vertices(system))
    assert vertices
    eps = finite_epsilon(rows, rhs, width)
    cost = tuple(eps ** (i + 1) for i in range(width))
    objectives = {dot(cost, v): v for v in vertices}
    assert len(objectives) == len(vertices)
    winner = min(vertices)
    assert objectives[min(objectives)] == winner
    counters['reference_vertices'] += len(vertices)
    return tuple(i for i, v in enumerate(winner) if v > 0)


def original_certificate(system, vector):
    size = len(system.rhs) + 1
    assert len(vector) == 2 * size and vector[size - 1] + vector[-1] == 1
    if vector[size - 1] > 0:
        ray = vector[:size]
        assert not any(vector[size:])
        solution = feasible_point(system.matrix, system.rhs, system.variables, ray[:-1])
        assert all(dot(row, solution) + s == b
                   for row, s, b in zip(system.matrix, ray[:-1], system.rhs, strict=True))
        return 1, tuple(solution)
    assert not any(vector[:size])
    ray = vector[size:]
    certificate = ray[:-1]
    assert all(dot([row[j] for row in system.matrix], certificate) == 0
               for j in range(system.variables))
    assert dot(system.rhs, certificate) == -1
    rank = len(independent_rows(system.matrix))
    assert sum(v > 0 for v in certificate) <= rank + 1
    return -1, certificate


def verify_product(matrix, rhs, cost, counters):
    systems = alternatives(matrix, rhs, cost)
    rows, bounds, width = product_data(systems)
    labels, offset = [], 0
    for system in systems:
        labels.extend(offset + i for i in reference_support(system, counters))
        offset += 2 * (len(system.rhs) + 1)
    vector = support_solution(rows, bounds, width, tuple(labels))
    assert vector is not None
    certificates, offset = [], 0
    for system in systems:
        end = offset + 2 * (len(system.rhs) + 1)
        certificates.append(original_certificate(system, vector[offset:end]))
        offset = end
    (feasible, x), (improves, direction), (finite, pair) = certificates
    if feasible < 0:
        return 'infeasible'
    if improves > 0:
        assert all(dot(row, direction) <= 0 for row in matrix) and dot(cost, direction) > 0
        return 'unbounded'
    assert finite == 1
    n, m = len(cost), len(rhs)
    scale = pair[-1]
    x = tuple(v / scale for v in pair[:n])
    y = tuple(v / scale for v in pair[n:n + m])
    slacks = tuple(b - dot(row, x) for row, b in zip(matrix, rhs, strict=True))
    assert scale >= 1 and min((*y, *slacks), default=0) >= 0
    assert all(dot([row[j] for row in matrix], y) == c for j, c in enumerate(cost))
    assert dot(rhs, y) == dot(cost, x)
    assert all(a + b > 0 for a, b in zip(slacks, y, strict=True))
    return 'finite'


def verify_original_certificates():
    rng = Random(32)
    counters = Counter()
    cases = [(((1,), (-1,)), (3, -1), (1,), 'finite'),
             (((-1,),), (0,), (1,), 'unbounded'),
             (((1,), (-1,)), (0, -1), (1,), 'infeasible'),
             (((1,), (-1,)), (1, -1), (0,), 'finite'),
             ((), (), (0,), 'finite'), ((), (), (1,), 'unbounded'),
             (((),), (F(-1, 2**180),), (), 'infeasible')]
    for matrix, rhs, cost, expected in cases:
        assert verify_product(matrix, rhs, cost, counters) == expected
        counters[expected] += 1
    for _ in range(40):
        m, n = rng.randint(1, 4), rng.randint(1, 2)
        matrix = tuple(tuple(F(rng.randint(-3, 3), rng.randint(1, 7)) for _ in range(n))
                       for _ in range(m))
        rhs = tuple(F(rng.randint(-3, 3), rng.randint(1, 7)) for _ in range(m))
        system = System(matrix, rhs, n)
        rows, bounds, size = pair_data(system)
        support = reference_support(system, counters)
        vector = support_solution(rows, bounds, 2 * size, support)
        assert vector is not None
        side, _ = original_certificate(system, vector)
        counters['random_positive' if side > 0 else 'random_farkas'] += 1
    return dict(counters)


def check_projection_example():
    system = System(((-1,), (F(10, 3),)), (0, F(1, 3)), 1)
    warm_point = F(1, 20)
    slacks = [b - row[0] * warm_point for row, b in zip(system.matrix, system.rhs, strict=True)]
    assert min(slacks) > 0
    normal, = kernel(system.slack_basis(), 3)
    ones = (1, 1, 1)
    projection = tuple(1 - value * dot(normal, ones) / dot(normal, normal) for value in normal)
    assert projection == (F(-1, 11), F(37, 55), F(61, 55))
    assert dot(normal, projection) == 0
    return [str(value) for value in projection]


def check_verified_early_support():
    system = System(((0,),), (F(3, 7),), 1)
    rows, rhs, size = pair_data(system)
    incomplete = support_solution(rows, rhs, 2 * size, (1, 2))
    overinclusive = support_solution(rows, rhs, 2 * size, (0, 1, 2))
    assert incomplete is None
    assert overinclusive == (F(3, 7), 1, 0, 0)
    assert original_certificate(system, overinclusive) == (1, (0,))
    return True


def duality_rows(rows, rhs, width):
    """Return a polynomial row basis H(t) using a fixed original affine basis."""
    direction = kernel(rows, width)
    x0 = tuple(solve_equalities(rows, rhs, width))
    dual_directions = kernel((rhs,), len(rhs))
    j = next(i for i, b in enumerate(rhs) if b)
    normalization = tuple(value / rhs[j] for value in map(F, rows[j]))

    def evaluate(value):
        cost = tuple(value ** (i + 1) for i in range(width))
        result = []
        for z in direction:
            result.append((*z, *(-dot(cost, z) * w for w in normalization), 0))
        for y in dual_directions:
            result.append((*(0,) * width, *(-dot(col, y) for col in zip(*rows)), 0))
        result.append((*x0, *(c - dot(cost, x0) * w
                              for c, w in zip(cost, normalization, strict=True)), 1))
        return tuple(result)

    return evaluate


def polynomial_product(left, right):
    result = [F(0)] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return tuple(result)


@cache
def interpolation_basis(count):
    result = []
    for i in range(count):
        basis, denominator = (F(1),), 1
        for j in range(count):
            if i != j:
                basis = polynomial_product(basis, (-j, 1))
                denominator *= i - j
        result.append(tuple(a / denominator for a in basis))
    return tuple(result)


def interpolate(values):
    return tuple(dot(values, column) for column in zip(*interpolation_basis(len(values))))


def polynomial_value(coefficients, t):
    return sum(a * t ** k for k, a in enumerate(coefficients) if a)


class PolynomialMother:
    def __init__(self, evaluate, rank):
        self.evaluate = evaluate
        self.rank = rank
        self.size = 2 * rank + 1
        self.samples = tuple(evaluate(F(i)) for i in range(2 * rank + 1))
        self.reference = tuple(independent_rows(list(zip(*self.samples[0]))))
        assert len(self.reference) == self.rank
        assert self.polynomial(self.reference)[0] and not any(self.polynomial(self.reference)[1:])

    def det(self, rows, cols):
        return determinant([[row[j] for j in cols] for row in rows])

    @cache
    def polynomial(self, cols):
        if len(set(cols)) != len(cols):
            return (F(0),) * len(self.samples)
        coeff = interpolate(tuple(self.det(rows, cols) for rows in self.samples))
        assert polynomial_value(coeff, -1) == self.det(self.evaluate(F(-1)), cols)
        return coeff

    def leading(self, cols):
        return next(((k, a) for k, a in enumerate(self.polynomial(cols)) if a), None)


def monomial_mul(x, y):
    return x[0] + y[0], x[1] * y[1]


def monomial_div(x, y):
    return x[0] - y[0], x[1] / y[1]


def positive_key(x):
    return -x[0], x[1]


def monomial_paths(size, edges):
    scales = [(0, F(1))] * size
    for _ in range(size - 1):
        old = scales
        scales = old.copy()
        for start, end, cost in edges:
            scales[end] = min(scales[end], monomial_mul(old[start], cost), key=positive_key)
    assert all(positive_key(scales[end]) <= positive_key(monomial_mul(scales[start], cost))
               for start, end, cost in edges)
    return scales


def symbolic_chart(table, price, shift):
    precision = (4 * 10**6 * table.size**3 - 1).bit_length()
    spec = parameters(table.size, precision)
    q = 1 << (spec.grid_bits + 4)
    pivots, leading_rows, edges = [], [], []
    groups = list(range(table.size))
    used = set()
    for r in range(1, table.rank + 1):
        raw, scores = {}, {}
        for j in range(table.size):
            cols = (*pivots, j, *table.reference[r:])
            used.add(cols)
            term = table.leading(cols)
            if term is not None:
                power, value = term
                raw[j] = term
                scores[j] = F(scaled_log(abs(value), q), q) - shift * power - price[j]
        pivot = max(scores, key=scores.get)
        pivots.append(pivot)
        ratios = {j: monomial_div(term, raw[pivot]) for j, term in raw.items()}
        leading_rows.append(ratios)
        for j, (power, value) in ratios.items():
            if j == pivot:
                continue
            lower, upper = multiplicative_bounds(scores[j] - scores[pivot], spec)
            magnitude = power, abs(value)
            edges.append((pivot, j, monomial_div((0, upper), magnitude)))
            if lower is not None:
                edges.append((j, pivot, monomial_div(magnitude, (0, lower))))
                old, new = groups[j], groups[pivot]
                groups = [new if group == old else group for group in groups]
    scales = monomial_paths(table.size, edges)
    constant_rows, vanishing = [], 0
    for pivot, row in zip(pivots, leading_rows, strict=True):
        constant = [F(0)] * table.size
        for j, term in row.items():
            if groups[j] == groups[pivot]:
                power, value = monomial_mul(term, monomial_div(scales[j], scales[pivot]))
                assert power >= 0
                if power == 0:
                    constant[j] = value
                else:
                    vanishing += 1
        constant_rows.append(constant)
    assert determinant([[row[j] for j in pivots] for row in constant_rows]) == 1
    terminal, base, swaps = bounded_chart(constant_rows, pivots)
    grid = F(2) ** (-precision - 2)
    chart = [[grid * ((value / grid + F(1, 2)) // 1) for value in row] for row in terminal]
    return chart, base, scales, used, vanishing, swaps, 4 * grid


def verify_symbolic_charts():
    report = Counter()
    small = ((0,) * 9, tuple(2 * (j % 3 - 1) for j in range(9)),
             (0, 0, 0, 0, -512, 512, 0, 0, 0))
    vanishing_price = (-4, 3, 24580, -8191, 1, -2, 8190, 3, 8191, -2, -24574, -16387, -2)
    swap_system = System(((-1, 0), (0, -1), (1, 1), (-12, 0), (11, -12), (23, 23)),
                         (0, 0, F(1, 11), 0, 0, F(12, 11)), 2)
    cases = [(System(((0,),), (rhs,), 1), 512, 512, small) for rhs in (F(3, 7), F(-5, 11))]
    cases.append((System(((1,), (-1,)), (F(4, 3), F(-2, 3)), 1), 8192, 8192, (vanishing_price,)))
    cases.append((swap_system, 51050, 512, ((0,) * 29,)))
    for system, shift, exponent, prices in cases:
        rows, bounds, size = pair_data(system)
        width = 2 * size
        evaluate = duality_rows(rows, bounds, width)
        mother_table = PolynomialMother(evaluate, width)
        t = F(2) ** (-exponent)
        finite_rows = evaluate(t)
        for price in prices:
            chart, base, scales, used, vanished, swaps, error = symbolic_chart(mother_table, price,
                                                                               shift)
            for actual in (tuple(F(2) ** (-v) for v in price),
                           tuple(coef * t ** power for power, coef in scales)):
                exact = scaled_basis(finite_rows, actual, base)
                assert all(abs(a - b) < error for r, s in zip(chart, exact, strict=True)
                           for a, b in zip(r, s, strict=True))
                report['reference_scalings'] += 1
            assert len(used) <= width * mother_table.size
            report['symbolic_quotes'] += 1
            report['queried_minors'] += len(used)
            report['vanishing_internal_terms'] += vanished
            report['constant_chart_swaps'] += swaps
        # The reference KKT subspace itself gives exactly the original support.
        if mother_table.size == 9:
            equations = kernel(finite_rows, mother_table.size)
            found = set()
            for count in range(1, len(equations) + 2):
                for cols in combinations(range(mother_table.size), count):
                    line = kernel([tuple(row[j] for j in cols) for row in equations], count)
                    if len(line) == 1 and (all(v > 0 for v in line[0]) or all(v < 0 for v in line[0])):
                        found.update(j for j in cols if j < width)
            assert found == set(reference_support(system, Counter()))
            report['complete_auxiliary_labels'] += width
    assert report['vanishing_internal_terms']
    assert report['constant_chart_swaps'] == 2
    return dict(report)


if __name__ == '__main__':
    print(json.dumps({'original': verify_original_certificates(),
                      'symbolic': verify_symbolic_charts(),
                      'projection_example': check_projection_example(),
                      'verified_early_support': check_verified_early_support(),
                      'bounded_leading_log_exponents': [
                          decimal9(strict_quota(SIX_RATE) + 7 + FLOW_SLACK + gamma)
                          for gamma in (1, 2, 3)]}, sort_keys=True))
