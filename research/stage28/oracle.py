"""Exact checks of the circuit game and of certificates lifted to the original LP."""

from fractions import Fraction as F
from itertools import combinations, product
import json
from math import inf
from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from research.stage15.block_intervals import dot, solve_square
from research.stage15.check_cactus import basis_tableau
from research.stage17.real_trace import bounded_vertices, dyadic_log, pow2
from research.stage19.certificate_histories import make_chart
from research.stage25.calibration import Restart, exact_labels
from research.stage26.geometry import partition_factors
from research.stage26.support import verify_lp
from research.stage27.alternatives import (
    clip, directed_distance, logarithmic_widths, oriented_circuits, repair, true_sides,
)
from research.stage27.decoder import ModularMotherChart


def pivot_support_witness(rows, n, pivots, support_limit):
    """Union of all supports witnessed using at most support_limit basic rows."""
    assert all(tuple(row[j] for j in pivots) == tuple(F(i == k) for k in range(len(rows)))
               for i, row in enumerate(rows))
    witness = (F(0),) * n
    for k in range(1, min(support_limit, len(rows)) + 1):
        for selected in combinations(rows, k):
            columns = tuple(zip(*selected))
            for active in combinations(columns, k - 1):
                coefficients = solve_square(((1,) * k, *active), (1, *(0,) * (k - 1)))
                if coefficients is None or min(coefficients) < 0:
                    continue
                vector = tuple(dot(column, coefficients) for column in columns)
                new_coordinate = any(x > 0 and y == 0 for x, y in zip(vector, witness, strict=True))
                if min(vector) >= 0 and new_coordinate:
                    witness = tuple(x + y for x, y in zip(vector, witness, strict=True))
                    if all(witness):
                        return witness
    return witness


def verify_original(rows, dual, witness, side, target):
    assert min(witness) >= 0 and witness[target] > 0
    orthogonal_rows = dual if side == 1 else rows
    assert all(dot(witness, row) == 0 for row in orthogonal_rows)
    base_index = next(i for i, row in enumerate(rows) if row[target])
    fixed = tuple(x / rows[base_index][target] for x in rows[base_index])
    free = [tuple(x - row[target] * y for x, y in zip(row, fixed, strict=True))
            for i, row in enumerate(rows) if i != base_index]
    remaining = tuple(i for i in range(len(fixed)) if i != target)
    normalized = tuple(witness[i] / witness[target] for i in (target, *remaining))
    matrix = [[-row[i] for row in free] for i in remaining]
    rhs = [fixed[i] for i in remaining]
    return verify_lp(matrix, rhs, len(free), side, normalized)


def quote(chart, prices):
    for _ in range(chart.n + 2):
        try:
            return chart.reply(prices)
        except Restart:
            continue
    raise AssertionError('unexpectedly many restarts on the small fixture')


def sparse_pivot_family(rank, tail, hidden, seed):
    """Each triple sums strictly positive, yet each pair shares a negative tail column."""
    assert rank % 3 == 0 and tail >= 3
    rng = Random(seed)
    table = []
    for i in range(rank):
        block, position = divmod(i, 3)
        row = []
        for j in range(tail):
            if (j + block) % 3 == position:
                entry = pow2(4 + rng.randrange(4) - hidden)
            else:
                entry = -pow2(rng.randrange(3) - hidden)
            row.append(entry)
        table.append(row)
    return table


def check_sparse_certificates():
    results = []
    for r, s in ((3, 3), (6, 6)):
        positive, negative = make_chart(sparse_pivot_family(r, s, 150, r + s))
        n = r + s
        unit = [F(1)] * n
        for side in (1, -1):
            rows, dual = (positive, negative) if side == 1 else (negative, positive)
            original_basis = tuple(range(r) if side == 1 else range(r, n))
            chart = ModularMotherChart(rows, original_basis)
            short, short_dual, pivots, _, _ = quote(chart, (0,) * n)
            complement = tuple(i for i in range(n) if i not in pivots)
            assert pivots == original_basis
            assert short == [tuple(F(i == j) for i in range(n)) for j in pivots]
            assert short_dual == [tuple(F(i == j) for i in range(n)) for j in complement]
            labels = tuple(1 if i in pivots else -1 for i in range(n))
            blocks, _, _ = partition_factors(rows, unit, unit, labels)
            assert len(blocks) == n
            assert not any(pivot_support_witness(rows, n, pivots, 2))
            assert not any(pivot_support_witness(dual, n, complement, 2))
            source, source_pivots = (rows, pivots) if side == 1 else (dual, complement)
            witness = pivot_support_witness(source, n, source_pivots, 3)
            assert min(witness) > 0
            target = r
            assert labels[target] != side
            result = verify_original(rows, dual, witness, side, target)
            results.append({'n': n, 'zero_price_errors': sum(h != side for h in labels),
                            'unit_weight_blocks': len(blocks), 'one_or_two_row_cover': 0,
                            'three_row_cover': sum(x > 0 for x in witness),
                            'resets': chart.counters['restarts'], 'original_outcome': result})
    return results


def scaled_chart(rows, pivots, scales):
    canonical = basis_tableau(rows, pivots)
    return [tuple(x * scales[i] / scales[t] for i, x in enumerate(row))
            for row, t in zip(canonical, pivots, strict=True)]


def check_explicit_lift():
    hidden = 250
    positive, negative = make_chart([[pow2(3-hidden), -pow2(-hidden)],
                                     [-pow2(-hidden), pow2(3-hidden)]])
    results = []
    for side in (1, -1):
        rows, dual = (positive, negative) if side == 1 else (negative, positive)
        chart = ModularMotherChart(rows, (0, 1) if side == 1 else (2, 3))
        zero, _, zero_pivots, _, _ = quote(chart, (0,) * 4)
        assert exact_labels(zero, zero_pivots, chart.eps)[2] != side
        short, short_dual, pivots, _, _ = quote(chart, (0, 0, -side*hidden, -side*hidden))
        complement = tuple(i for i in range(4) if i not in pivots)
        primal_scale = chart.scales
        assert len(set(primal_scale)) > 1
        dual_scale = [1 / d for d in primal_scale]
        exact = scaled_chart(rows, pivots, primal_scale)
        exact_dual = scaled_chart(dual, complement, dual_scale)
        error = max(abs(x-y) for a, b in zip((*exact, *exact_dual), (*short, *short_dual), strict=True)
                    for x, y in zip(a, b, strict=True))
        assert error <= chart.error
        source, source_pivots, original, scales = ((short, pivots, exact, primal_scale) if side == 1 else
                                                   (short_dual, complement, exact_dual, dual_scale))
        vertices = bounded_vertices(source, 4, F(0), F(1))
        extreme = [max(vertices, key=lambda v: v[i]) for i in range(4)]
        short_vector = tuple(sum(c)/4 for c in zip(*extreme))
        assert min(short_vector) > len(source) * chart.error
        coefficients = [short_vector[i] for i in source_pivots]
        witness = tuple(dot(coefficients, col) / d for col, d in zip(zip(*original), scales, strict=True))
        result = verify_original(rows, dual, witness, side, 2)
        results.append({'original_outcome': result, 'min_short_margin': str(min(short_vector)),
                        'exact_graph_error': str(error), 'fixed_target': 2,
                        'nonunit_reference_scale': len(set(primal_scale)) > 1})
    return results


def centered_threshold(circuits, p, index, side, beta):
    alternatives = []
    for u in circuits:
        if u[index] <= 0:
            continue
        a_i = dyadic_log(u[index])
        others = [p[j] + side*(a_i-dyadic_log(abs(uj)) - beta*(uj < 0))
                  for j, uj in enumerate(u) if j != index and uj]
        alternatives.append(min(others, default=inf) if side == 1 else max(others, default=-inf))
    return max(alternatives, default=-inf) if side == 1 else min(alternatives, default=inf)


def increase_prices(p, log_widths, limit, gain):
    return tuple(clip(pi + gain + li, pi, limit) for pi, li in zip(p, log_widths, strict=True))


def one_sided(circuits, p, limit, k, beta):
    return increase_prices(p, logarithmic_widths(circuits, p, 1, beta, k), limit, k)


def check_one_sided_answers(circuits, n, limit, k, beta):
    rng = Random(28)
    history = []
    error = 2
    for _ in range(40):
        p = tuple(rng.randint(-limit, limit) for _ in range(n))
        exact = logarithmic_widths(circuits, p, 1, beta, 2*k)
        approximate = tuple(value + rng.randint(-error, error) for value in exact)
        repair(p, increase_prices(p, approximate, limit, k), history, limit)
    answers = 0
    for p in [*(p for p, _ in history), (0,) * n]:
        exact = logarithmic_widths(circuits, p, 1, beta, 2*k)
        lower = increase_prices(p, exact, limit, k-error)
        upper = increase_prices(p, exact, limit, k+error)
        envelopes = [tuple(v + directed_distance(p, previous) for v in answer)
                     for previous, answer in history]
        extension = tuple(min(values) for values in zip(upper, *envelopes, strict=True))
        assert all(a <= b <= c for a, b, c in zip(lower, extension, upper, strict=True))
        for previous, answer in history:
            if previous == p:
                assert extension == answer
        answers += 1
    return answers


def check_circuit_game():
    positive = ((F(2), F(1), F(0), F(0), F(0)), (F(0), F(0), F(1), F(-1), F(-1)))
    negative = ((F(-1), F(2), F(0), F(0), F(0)), (F(0), F(0), F(1), F(1), F(0)),
                (F(0), F(0), F(1), F(0), F(1)))
    n, k = 5, 8
    limit, beta = 8*k, 4*k
    groups = tuple(oriented_circuits(rows, n) for rows in (positive, negative))
    sides = true_sides(groups, n)
    assert sides == (1, 1, -1, -1, -1)
    comparisons = 0
    for p in product((-47, -18, 0, 17, 44), repeat=n):
        logs = [logarithmic_widths(cs, p, h, beta, k) for h, cs in zip((1, -1), groups, strict=True)]
        for i, pi in enumerate(p):
            lower = centered_threshold(groups[0], p, i, 1, beta) + k
            upper = centered_threshold(groups[1], p, i, -1, beta) - k
            assert lower <= upper
            direct = clip(pi + logs[0][i] - logs[1][i], -limit, limit)
            folded = clip(clip(clip(pi, lower, upper), pi-k, pi+k), -limit, limit)
            assert direct == folded
            comparisons += 1

    lambda_bound = (2*n - 1).bit_length() + 2
    pair_checks = 0
    for u, v in product(*groups):
        both = [(x*y > 0, dyadic_log(abs(x*y))) for x, y in zip(u, v, strict=True) if x*y]
        if both:
            pos = max(a for h, a in both if h)
            neg = max(a for h, a in both if not h)
            assert abs(pos-neg) <= lambda_bound
            pair_checks += 1

    responses = 0
    for i, h in enumerate(sides):
        cs = groups[0] if h == 1 else groups[1]
        v = next(u for u in cs if u[i] > 0 and min(u) >= 0)
        support = tuple(j for j in range(n) if v[j])
        log_v = {j: dyadic_log(v[j]) for j in support}
        if h == 1:
            for x, y, z in product(support, repeat=3):
                assert (log_v[x]-log_v[y]+k) + (log_v[y]-log_v[z]+k) == log_v[x]-log_v[z]+2*k
        else:
            p = tuple(-log_v[j]-2 if j in support else limit for j in range(n))
            assert one_sided(groups[0], p, limit, k, beta) == p
            for u in groups[0]:
                if u[i] <= 0:
                    continue
                j = max((j for j in support if u[j] < 0), key=lambda j: dyadic_log(-u[j])+log_v[j])
                reward = dyadic_log(u[i])-dyadic_log(-u[j])+k-beta
                assert reward <= log_v[j]-log_v[i]+k-beta+lambda_bound
                responses += 1
    point = (-limit,) * n
    while (step := one_sided(groups[0], point, limit, k, beta)) != point:
        assert any(a < b for a, b in zip(point, step, strict=True))
        point = step
    assert tuple(1 if p > 0 else -1 for p in point) == sides

    mixed = oriented_circuits(((F(1), F(-1), F(-1)),), 3)
    corners = ((0, 2*k, 6*k), (0, 6*k, 2*k))
    assert all(one_sided(mixed, p, limit, k, beta) == p for p in corners)
    midpoint = (0, 4*k, 4*k)
    assert one_sided(mixed, midpoint, limit, k, beta)[0] == k
    repaired_points = check_one_sided_answers(groups[0], n, limit, k, beta)
    return {'coordinate_formula_checks': comparisons, 'signed_pair_checks': pair_checks,
            'min_policy_responses': responses, 'least_fixed_point': point,
            'nonconvex_midpoint_displacement': k, 'one_sided_integer_checks': repaired_points}


if __name__ == '__main__':
    print(json.dumps({'game': check_circuit_game(), 'sparse_original': check_sparse_certificates(),
                      'explicit_scale': check_explicit_lift()}, indent=2))
