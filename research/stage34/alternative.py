"""Exact checks for scaling, short residual LPs and original circuit repair."""

from collections import Counter, deque
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
import json
from math import prod
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage28.univariate import certificate_systems, floor_scaled, phase_one, short_solution, validate
from research.stage31.alternative import affine_space, dot, scale, unique_system, unit


@dataclass(frozen=True)
class Chart:
    rows: tuple
    basis: tuple
    width: int


def bounded_chart(matrix, width):
    """Complete pivoting, followed by swaps increasing absolute volume."""
    work = [list(map(F, row)) for row in matrix]
    input_rows = list(range(len(work)))
    columns = list(range(width))
    rank = 0
    while rank < min(len(work), width):
        _, i, j = max((abs(work[i][j]), i, j)
                      for i in range(rank, len(work)) for j in columns[rank:])
        if work[i][j] == 0:
            break
        work[rank], work[i] = work[i], work[rank]
        input_rows[rank], input_rows[i] = input_rows[i], input_rows[rank]
        chosen = columns.index(j)
        columns[rank], columns[chosen] = columns[chosen], columns[rank]
        work[rank] = list(scale(work[rank], 1 / work[rank][j]))
        for i in range(rank + 1, len(work)):
            factor = work[i][j]
            work[i] = [a - factor * b for a, b in zip(work[i], work[rank], strict=True)]
        rank += 1
    keep = tuple(matrix[i] for i in input_rows[:rank])
    basis = columns[:rank]
    while rank:
        pivot = tuple(tuple(row[j] for j in basis) for row in keep)
        vectors = tuple(unique_system(pivot, col, rank) for col in zip(*keep, strict=True))
        table = tuple(zip(*vectors, strict=True))
        change = next(((i, j) for i, row in enumerate(table)
                       for j, value in enumerate(row) if abs(value) > 2), None)
        if change is None:
            return Chart(table, tuple(basis), width)
        i, j = change
        basis[i] = j
    return Chart((), (), width)


def graph(chart):
    neighbors = [[] for _ in range(chart.width)]
    base = set(chart.basis)
    for i, row in zip(chart.basis, chart.rows, strict=True):
        for j, value in enumerate(row):
            if j not in base and value:
                neighbors[i].append(j)
                neighbors[j].append(i)
    return neighbors


def pair_circuits(chart):
    """One true circuit for each pair, via a shortest bipartite path."""
    neighbors = graph(chart)
    base = dict(zip(chart.basis, chart.rows, strict=True))
    for first in range(chart.width):
        predecessors = {first: None}
        pending = deque([first])
        while pending:
            u = pending.popleft()
            for v in neighbors[u]:
                if v not in predecessors:
                    predecessors[v] = u
                    pending.append(v)
        for last in range(first + 1, chart.width):
            if last not in predecessors:
                continue
            path = [last]
            while path[-1] != first:
                path.append(predecessors[path[-1]])
            path.reverse()
            offset = int(path[0] in base)
            witness = [F(0)] * chart.width
            witness[path[offset]] = F(1)
            for i in range(offset + 2, len(path), 2):
                previous, middle, current = path[i - 2:i + 1]
                row = base[middle]
                witness[current] = -row[previous] * witness[previous] / row[current]
            for i, row in base.items():
                witness[i] = -sum(row[j] * witness[j] for j in range(chart.width) if j not in base)
            assert witness[first] and witness[last]
            assert all(dot(row, witness) == 0 for row in chart.rows)
            yield first, last, tuple(witness)


def bounded_scaling(chart, cap):
    ratios = {}
    for i, j, witness in pair_circuits(chart):
        value = abs(witness[j] / witness[i])
        ratios[i, j], ratios[j, i] = value, 1 / value
    distance = [F(1)] * chart.width
    paths = [(i,) for i in range(chart.width)]
    for _ in range(chart.width):
        next_distance, next_paths = distance.copy(), paths.copy()
        for (i, j), ratio in ratios.items():
            cost = distance[i] * cap / ratio
            if cost < next_distance[j]:
                next_distance[j], next_paths[j] = cost, paths[i] + (j,)
        if distance == next_distance:
            assert all(r * distance[j] <= cap * distance[i] for (i, j), r in ratios.items())
            return tuple(distance), (), ratios
        distance, paths = next_distance, next_paths
    long_path = next(path for path in paths if len(path) == chart.width + 1)
    for j, v in enumerate(long_path):
        if v in long_path[:j]:
            cycle = long_path[long_path.index(v):j + 1]
            assert prod(ratios[i, j] for i, j in zip(cycle[:-1], cycle[1:], strict=True)) > cap ** (len(cycle) - 1)
            return None, cycle, ratios
    raise AssertionError("missing repeated vertex")


def rounded_candidate(chart, target, bound):
    width = chart.width
    precision = 1 << (64 * width * width * bound * bound).bit_length()
    margin = F(1, 16 * width * bound)
    rows = tuple(tuple(F(floor_scaled(value, precision, 2), precision) for value in row) for row in chart.rows)
    inequalities = rows + tuple(scale(row, -1) for row in rows)
    rhs = (margin,) * len(inequalities)
    inequalities += tuple(unit(i, width) for i in range(width))
    rhs += (bound,) * width
    target_row = unit(target, width)
    inequalities += (target_row, scale(target_row, -1))
    rhs += (1, -1)
    return phase_one(inequalities, rhs, width)


def kernel_support(matrix, support):
    restricted = tuple(tuple(row[j] for j in support) + (0,) for row in matrix)
    return affine_space(restricted, len(support))[1]


def conformal_atoms(matrix, point):
    """Decompose an exact vector into conformal circuits with independent support steps."""
    remainder = tuple(point)
    width = len(point)
    while any(remainder):
        current = tuple(remainder)
        while True:
            support = tuple(j for j, value in enumerate(current) if value)
            directions = kernel_support(matrix, support)
            if len(directions) == 1:
                direction = directions[0]
                if current[support[0]] * direction[0] < 0:
                    direction = scale(direction, -1)
                break
            base_value = current[support[0]]
            direction = next(d for d in directions
                             if any(base_value * v != d[0] * current[j]
                                    for j, v in zip(support, d, strict=True)))
            if not any(v * current[j] > 0 for j, v in zip(support, direction, strict=True)):
                direction = scale(direction, -1)
            step = min(current[j] / v for j, v in zip(support, direction, strict=True) if v * current[j] > 0)
            updated = [F(0)] * width
            for j, v in zip(support, direction, strict=True):
                updated[j] = current[j] - step * v
                assert updated[j] * current[j] >= 0
            current = tuple(updated)
        step = min(remainder[j] / v for j, v in zip(support, direction, strict=True))
        full_direction = [F(0)] * width
        for j, v in zip(support, direction, strict=True):
            full_direction[j] = v
        atom = scale(full_direction, step)
        assert all(dot(row, atom) == 0 for row in matrix)
        remainder = tuple(a - b for a, b in zip(remainder, atom, strict=True))
        yield tuple(full_direction), step


def conformal_circuits(matrix, point):
    for direction, weight in conformal_atoms(matrix, point):
        yield scale(direction, weight)


def near_in_box(matrix, point, lower, upper, cap):
    """Retain only the parts of circuits needed by bounds excluding zero."""
    requirements = tuple(max(0, a, -b) for a, b in zip(lower, upper, strict=True))
    atoms = tuple(conformal_atoms(matrix, point))
    used = [F(0)] * len(atoms)
    values = (F(0),) * len(point)
    for i, need in enumerate(requirements):
        for j, (direction, capacity) in enumerate(atoms):
            remaining = need - abs(values[i])
            if remaining <= 0:
                break
            if direction[i] and capacity > used[j]:
                if max(map(abs, direction)) > cap * abs(direction[i]):
                    return None, direction
                increment = min(capacity - used[j], remaining / abs(direction[i]))
                used[j] += increment
                values = tuple(a + increment * b for a, b in zip(values, direction, strict=True))
        assert abs(values[i]) >= need
    assert all(a <= v <= b for a, v, b in zip(lower, values, upper, strict=True))
    assert max(map(abs, values)) <= cap * sum(requirements)
    assert all(dot(row, values) == 0 for row in matrix)
    return values, None


def repair(chart, candidate, target, stats, bound):
    if candidate is None:
        stats["empty_boxes"] += 1
        return None
    projected = list(candidate)
    basis = set(chart.basis)
    for i, row in zip(chart.basis, chart.rows, strict=True):
        projected[i] = -sum(row[j] * candidate[j] for j in range(chart.width) if j not in basis)
    assert all(dot(row, projected) == 0 for row in chart.rows)
    stats["projected_with_negative"] += int(min(projected) < 0)
    large_bad_circuit = False
    for circuit in conformal_circuits(chart.rows, projected):
        stats["exact_circuits"] += 1
        if circuit[target] > 0 and min(circuit) >= 0:
            return scale(circuit, 1 / circuit[target])
        if min(circuit) < 0 and any(value < 0 and circuit[target] > -bound * value for value in circuit):
            large_bad_circuit = True
    assert large_bad_circuit
    stats["repair_rejections"] += 1
    return None


def witness(matrix, target, width, log_cap, stats, scaling=True):
    if scaling:
        cap = 1 << log_cap
        first = bounded_chart(matrix, width)
        rescaling, cycle, ratios = bounded_scaling(first, cap)
        if rescaling is None:
            stats["cycle_rejections"] += 1
            return None
        transformed = tuple(tuple(value / d for value, d in zip(row, rescaling, strict=True)) for row in matrix)
        bound = cap**3
    else:
        rescaling = (1,) * width
        transformed = matrix
        bound = 1 << log_cap
    chart = bounded_chart(transformed, width)
    candidate = rounded_candidate(chart, target, bound)
    found = repair(chart, candidate, target, stats, bound)
    if found is None:
        return None
    original = tuple(value / d for value, d in zip(found, rescaling, strict=True))
    assert min(original) >= 0 and all(dot(row, original) == 0 for row in matrix)
    assert len(kernel_support(matrix, tuple(i for i, value in enumerate(original) if value))) == 1
    return scale(original, 1 / original[target])


def solve_lp(matrix, rhs, cost, log_cap, stats):
    for status, equations, demand in certificate_systems(matrix, rhs, cost):
        homogeneous = tuple((*row, -value) for row, value in zip(equations, demand, strict=True))
        target = len(equations[0])
        found = witness(homogeneous, target, target + 1, log_cap, stats)
        if found is not None:
            return status, validate(matrix, rhs, cost, status, found[:-1])
    return None


def normalized_init_pair(chart, anchor, cost, condition, tolerance):
    """Obtain an exact feasible primal-dual pair for the symmetric Init-LP."""
    n, rank = chart.width, len(chart.basis)
    anchor_scale = sum(map(abs, anchor)) or F(1)
    cost_scale = sum(map(abs, cost)) or F(1)
    d = scale(anchor, 1 / anchor_scale)
    c = scale(cost, 1 / cost_scale)
    primal_radius = 2 * condition
    dual_radius = 2 * condition if any(c) else 1
    a = tuple(row + scale(row, -1) + (0,) * n for row in chart.rows)
    eye = tuple(unit(i, n) for i in range(n))
    a += tuple(row + scale(row, F(-1, 2)) + row for row in eye)
    b = tuple(dot(row, d) for row in chart.rows) + (primal_radius,) * n
    coefficients = c + tuple(dual_radius - x for x in c) + (0,) * n
    primal_width, dual_width = 3 * n, rank + n
    total = 2 * (primal_width + dual_width)
    bound = 32 * n * (condition + 1)
    residual = tolerance / (1024 * (total + 1) * bound**2)
    needed = (4 * (total * bound + 1)) / residual
    grid = 1 << (((needed.numerator + needed.denominator - 1) // needed.denominator).bit_length())

    def append_equation(rows, targets, row, b_value):
        snapped = tuple(F(floor_scaled(x, grid, bound), grid) for x in row)
        fixed = F(floor_scaled(b_value, grid, bound), grid)
        rows.extend((snapped, scale(snapped, -1)))
        targets.extend((fixed + residual, -fixed + residual))

    rows, targets = [], []
    for row, target in zip(a, b, strict=True):
        append_equation(rows, targets, row + (0,) * (total - primal_width), target)
    for i, (col, target) in enumerate(zip(zip(*a, strict=True), coefficients, strict=True)):
        append_equation(rows, targets, (0,) * primal_width + col + scale(col, -1) + unit(i, primal_width), target)
    gap = coefficients + scale(b, -1) + b + (0,) * primal_width
    rows.append(tuple(F(floor_scaled(x, grid, bound), grid) for x in gap))
    targets.append(residual)
    rows.extend(unit(i, total) for i in range(total))
    targets.extend((bound,) * total)
    point = phase_one(rows, targets, total)
    assert point is not None

    primal = list(point[:primal_width])
    dual = tuple(point[primal_width + i] - point[primal_width + dual_width + i] for i in range(dual_width))
    defect = tuple(target - dot(row, primal) for row, target in zip(a, b, strict=True))
    assert max(map(abs, defect)) <= 2 * residual
    for i, j in enumerate(chart.basis):
        primal[j] += defect[i]
    for i, value in enumerate(defect[rank:]):
        primal[2 * n + i] += value
    for i, j in enumerate(chart.basis):
        primal[2 * n + j] -= defect[i]
    assert tuple(dot(row, primal) for row in a) == b

    middle = F(2 * primal_radius, 3)
    start_primal = tuple(middle + v for v in d) + (middle,) * n + tuple(middle - v for v in d)
    start_dual = (0,) * rank + tuple(v - F(2 * dual_radius, 3) for v in c)
    blend = 16 * residual
    primal = tuple((1 - blend) * u + blend * v for u, v in zip(primal, start_primal, strict=True))
    dual = tuple((1 - blend) * u + blend * v for u, v in zip(dual, start_dual, strict=True))
    slack = tuple(c_i - dot(col, dual) for c_i, col in zip(coefficients, zip(*a, strict=True), strict=True))
    assert min(primal) >= 0 and min(slack) >= 0
    assert tuple(dot(row, primal) for row in a) == b
    assert 0 <= dot(coefficients, primal) - dot(b, dual) <= tolerance
    return a, scale(b, anchor_scale), scale(coefficients, cost_scale), scale(primal, anchor_scale), scale(dual, cost_scale)


def circuits_for_check(matrix, width):
    for count in range(1, width + 1):
        for support in combinations(range(width), count):
            basis = kernel_support(matrix, support)
            if len(basis) != 1 or any(not x for x in basis[0]):
                continue
            circuit = [F(0)] * width
            for i, value in zip(support, basis[0], strict=True):
                circuit[i] = value
            yield tuple(circuit)


def checks():
    stats = Counter()
    original = ((F(1), F(0), F(-1), F(1), F(1)), (F(0), F(1), F(1), F(-2), F(1)))
    factors = (F(1, 2**950 + 29), F(2**840 + 21), F(7, 11), F(3, 2**512 + 11), F(2**655 + 33))
    transformed = tuple(tuple(v * f for v, f in zip(row, factors, strict=True)) for row in original)
    r = 2**712 + 9
    dense = (tuple(r * a + b for a, b in zip(*transformed, strict=True)),
             tuple((r + 1) * a + b for a, b in zip(*transformed, strict=True)))
    d, cycle, ratios = bounded_scaling(bounded_chart(dense, 5), 16)
    assert d is not None and not cycle
    after = [tuple(x * y for x, y in zip(circuit, d, strict=True)) for circuit in circuits_for_check(dense, 5)]
    assert max(max(abs(x) for x in circuit) / min(abs(x) for x in circuit if x) for circuit in after) <= 16**3
    original_witness = witness(dense, 2, 5, 4, stats)
    assert original_witness is not None and original_witness[2] == 1

    epsilon = F(1, 2**620 + 1)
    bad = ((F(1), F(0), F(1), F(-1)), (F(0), F(1), F(-1), 1 + epsilon))
    chart = bounded_chart(bad, 4)
    exact_bad_circuits = tuple(circuits_for_check(bad, 4))
    forward = max(abs(g[2] / g[0]) for g in exact_bad_circuits if g[0] and g[2])
    backward = max(abs(g[0] / g[2]) for g in exact_bad_circuits if g[0] and g[2])
    assert forward * backward >= 1 / epsilon
    candidate = rounded_candidate(chart, 2, 8)
    assert candidate is not None and repair(chart, candidate, 2, stats, 8) is None
    dual = affine_space(tuple((*row, 0) for row in bad), 4)[1]
    dual_witness = witness(dual, 2, 4, 650, stats, scaling=False)
    assert dual_witness is not None and all(dot(row, dual_witness) == 0 for row in dual)

    stable_target = tuple((*row, -row[0]) for row in bad)
    stable_witness = witness(stable_target, 4, 5, 3, stats, scaling=False)
    assert stable_witness == (1, 0, 0, 0, 1)

    box_matrix = ((1, 1, -1, -2),)
    close, rejected = near_in_box(box_matrix, (F(4), F(-1), F(1), F(1)), (2, -2, 0, 0), (4, -1, 5, 5), 2)
    assert close is not None and rejected is None
    close, rejected = near_in_box(((1, -100),), (F(100), F(1)), (0, 1), (100, 1), 2)
    assert close is None and rejected is not None
    stats["proximity_box_checks"] = 2

    d = (F(2**499 + 31, 13), epsilon, F(-2**500, 13), F(17, 3))
    c = (F(7), F(-2**463 - 7), F(2**460 + 3), -epsilon)
    tolerance = F(1, 2**32)
    augmented, rhs, objective, primal, dual = normalized_init_pair(chart, d, c, 16, tolerance)
    assert all(dot(row, primal) == b for row, b in zip(augmented, rhs, strict=True))
    assert all(dot(col, dual) <= ci for col, ci in zip(zip(*augmented, strict=True), objective, strict=True))
    assert 0 <= dot(objective, primal) - dot(rhs, dual) <= tolerance * sum(map(abs, d)) * sum(map(abs, c))
    stats["init_lp_original_pair_checks"] = 1

    cycle_table = ((F(1), F(0), F(1), F(1)), (F(0), F(1), F(1), 1 + epsilon))
    # The minimum product routine receives only ratios backed by the enumerated circuits.
    cycle_chart = Chart(cycle_table, (0, 1), 4)
    selected = tuple(pair_circuits(cycle_chart))
    assert len(selected) == 6
    for i, j, g in selected:
        assert len(kernel_support(cycle_table, tuple(k for k, x in enumerate(g) if x))) == 1
    # A tiny all-pair estimate can coexist with a much larger unsampled ratio.
    small_scale, no_cycle, sample_ratios = bounded_scaling(cycle_chart, 2)
    assert small_scale is not None and not no_cycle and max(sample_ratios.values()) <= 2

    cycle_table = ((F(1), F(0), F(1), F(1)), (F(0), F(1), F(1), F(100)))
    _, cycle, _ = bounded_scaling(Chart(cycle_table, (0, 1), 4), 2)
    assert cycle

    fixtures = (
        (((1, -1), (0, 1)), (0, -1), (1, 1), "infeasible"),
        (((1, -1),), (1,), (-2, 1), "unbounded"),
        (((1, 1, 0), (0, 0, 1)), (1, 0), (1, 1, 0), "optimal"),
    )
    for matrix, rhs, cost, expected in fixtures:
        data = tuple(tuple(map(F, row)) for row in matrix), tuple(map(F, rhs)), tuple(map(F, cost))
        result = solve_lp(*data, 4, stats)
        assert result is not None and result[0] == expected, result
        stats[expected] += 1
    random = Random(34011)
    outcomes = Counter()
    for _ in range(30):
        m, n = random.randint(1, 2), random.randint(1, 3)
        matrix = tuple(tuple(F(random.randint(-2, 2)) for _ in range(n)) for _ in range(m))
        rhs = tuple(F(random.randint(-2, 2)) for _ in range(m))
        cost = tuple(F(random.randint(-2, 2)) for _ in range(n))
        expected = next(kind for kind, a, b in certificate_systems(matrix, rhs, cost)
                        if short_solution(a, b) is not None)
        actual = solve_lp(matrix, rhs, cost, 8, Counter())
        assert actual is not None and actual[0] == expected
        outcomes[actual[0]] += 1
    stats["independent_status_checks"] = dict(outcomes)
    stats["verified_rescaling_circuits"] = len(after)
    stats["cycle_edges"] = len(cycle) - 1
    stats["large_imbalance_with_easy_target"] = 1
    return dict(stats)


if __name__ == "__main__":
    print(json.dumps(checks(), sort_keys=True))
