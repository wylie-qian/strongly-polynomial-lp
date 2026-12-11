"""One exact capped-coverage LP for every paired label at a real quote.

The tiny rational simplex is a finite verification backend. The asymptotic
implementation uses the ordinary polynomial-time short-data LP algorithm.
Every returned optimum is checked independently against a rational dual.
"""

from collections import Counter
from fractions import Fraction as F
import json
from math import isqrt
from pathlib import Path
from random import Random
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage27.alternatives import oriented_circuits
from research.stage31.decoder import LayeredMotherChart, Restart, check_chart
from research.stage34.alternative import bounded_chart


def dot(a, b):
    return sum((x*y for x, y in zip(a, b, strict=True)), F(0))


def max_lp(a, b, cost, *, return_dual=False):
    """Solve max cost*x, a*x<=b, x>=0 from its feasible slack basis."""
    width, count = len(cost), len(b)
    assert all(v >= 0 for v in b)
    original = tuple(tuple(map(F, row)) for row in a)
    rhs, objective = tuple(map(F, b)), tuple(map(F, cost))
    table = [[*row, *(F(i == j) for j in range(count)), value]
             for i, (row, value) in enumerate(zip(original, rhs, strict=True))]
    basis = list(range(width, width+count))
    c = (*objective, *((F(0),)*count))
    pivots = 0
    while True:
        basic_costs = tuple(c[j] for j in basis)
        entering = next((j for j in range(width+count) if j not in basis and
                         c[j] > sum(v*row[j] for v, row in zip(basic_costs, table, strict=True))), None)
        if entering is None:
            break
        candidates = [i for i, row in enumerate(table) if row[entering] > 0]
        assert candidates, 'unexpected unbounded verification LP'
        leaving = min(candidates, key=lambda i: (table[i][-1]/table[i][entering], basis[i]))
        pivot = [x/table[leaving][entering] for x in table[leaving]]
        table[leaving] = pivot
        basis[leaving] = entering
        for i, row in enumerate(table):
            if i != leaving and row[entering]:
                factor = row[entering]
                table[i] = [x-factor*y for x, y in zip(row, pivot, strict=True)]
        pivots += 1
    point = [F(0)]*width
    for j, row in zip(basis, table, strict=True):
        if j < width:
            point[j] = row[-1]
    dual = tuple(sum(c[j]*row[width+i] for j, row in zip(basis, table, strict=True))
                 for i in range(count))
    # This checker uses the original problem, not the reduced-cost decisions.
    assert min(point, default=0) >= 0 and min(dual, default=0) >= 0
    assert all(dot(row, point) <= value for row, value in zip(original, rhs, strict=True))
    assert all(dot(dual, column) >= value for column, value in zip(zip(*original), objective, strict=True))
    assert dot(objective, point) == dot(dual, rhs)
    result = tuple(point), dot(objective, point), pivots
    return (*result, dual) if return_dual else result


def parameters(n):
    # Preserve the existing two-integer-level feedback guarantee.  Its true
    # normalized amplitude can be only 1/12 after the common-scale comparison.
    root = 1+isqrt(n-1)
    tau = F(1, 32*root*(2*n+1))
    epsilon = tau*tau/F(256*(n+1))
    error_bound = epsilon/F(4*n)
    power = 1
    while F(1, power) > error_bound:
        power *= 2
    return tau, epsilon, F(1, power)


def precision(n):
    _, epsilon, error = parameters(n)
    return epsilon, error, error/256


def dual_rows(rows, pivots, n):
    return tuple(tuple(F(i == j) if i not in pivots else -rows[pivots.index(i)][j]
                       for i in range(n)) for j in range(n) if j not in pivots)


def paired(rows, opposite, n):
    zero = (F(0),)*n
    return tuple((*row, *zero) for row in rows)+tuple((*zero, *row) for row in opposite)


def box_program(rows, n, epsilon, tau=None):
    """Use signed coefficient pairs, each in [0,1], so |beta_i|<=1."""
    rank, slots = len(rows), 2*n
    variables = 2*rank + (slots if tau is not None else 0)
    a, b = [], []

    def add(coefficients, upper):
        a.append(tuple(coefficients)); b.append(F(upper))

    for i in range(variables):
        add([F(j == i) for j in range(variables)], 1)
    columns = []
    for i in range(slots):
        column = tuple(row[i] for row in rows)
        linear = (*column, *(-v for v in column), *((F(0),)*(variables-2*rank)))
        columns.append(linear)
        add(linear, 2)
        add([-v for v in linear], epsilon)
        if tau is not None:
            cover = [-v for v in linear]
            cover[2*rank+i] = tau
            add(cover, epsilon)
    return tuple(a), tuple(b), tuple(columns)


def coverage_labels(rows, opposite, n):
    tau, epsilon, _ = parameters(n)
    basis = paired(rows, opposite, n)
    a, b, columns = box_program(basis, n, epsilon, tau)
    rank = len(basis)
    objective = (0,)*(2*rank)+(1,)*(2*n)
    point, value, pivots = max_lp(a, b, objective)
    cover = point[2*rank:]
    y = tuple(dot(column, point) for column in columns)
    assert all(0 <= v <= 1 for v in cover)
    assert all(tau*v <= q+epsilon for v, q in zip(cover, y, strict=True))
    assert dot(y[:n], y[n:]) == 0  # The paired short charts are exact orthogonal complements.
    assert all(not (cover[i] >= F(1, 2) and cover[n+i] >= F(1, 2)) for i in range(n))
    labels = tuple(1 if cover[i] >= F(1, 2) else -1 for i in range(n))
    return labels, cover, value, pivots


def verify_chart(rows, opposite, n, stats, check_individual=True):
    labels, cover, value, pivots = coverage_labels(rows, opposite, n)
    stats.update(joint_lps=1, paired_labels=n, exact_optimality_certificates=1,
                 simplex_pivots=pivots)
    if check_individual:
        tau, epsilon, _ = parameters(n)
        basis = paired(rows, opposite, n)
        a, b, columns = box_program(basis, n, epsilon)
        for i, objective in enumerate(columns):
            _, maximum, _ = max_lp(a, b, objective)
            stats['independent_single_slot_checks'] += 1
            if maximum+epsilon >= tau*(2*n+1):
                assert cover[i] == 1
                stats['strong_slots_saturated'] += 1
    for side, matrix in ((1, rows), (-1, opposite)):
        for c in oriented_circuits(matrix, n):
            if min(c, default=0) < 0:
                continue
            peak = max(c)
            theta = F(1, 16*(1+isqrt(n-1)))
            for i, entry in enumerate(c):
                if entry >= theta*peak/2:
                    assert labels[i] == side
                    stats['short_circuit_visible_slots'] += 1
    return labels


def finite_charts():
    rng = Random(3601)
    stats = Counter()
    for n in range(1, 6):
        for rank in range(n+1):
            raw = tuple(tuple(F(i == j) if j < rank else F(rng.randrange(-4, 5), 4)
                              for j in range(n)) for i in range(rank))
            chart = bounded_chart(raw, n)
            other = dual_rows(chart.rows, chart.basis, n)
            verify_chart(chart.rows, other, n, stats)
    return dict(stats)


def perturbation_checks():
    rng = Random(3602)
    stats = Counter()
    for n, rank in ((3, 1), (4, 2), (5, 2), (5, 3)):
        raw = tuple(tuple(F(i == j) if j < rank else F(rng.randrange(-8, 9), 8)
                          for j in range(n)) for i in range(rank))
        tau, epsilon, error = parameters(n)
        short = tuple(tuple(a if j < rank else a+error*rng.choice((-1, 0, 1))/2
                            for j, a in enumerate(row)) for row in raw)
        pivots = tuple(range(rank))
        true_other = dual_rows(raw, pivots, n)
        short_other = dual_rows(short, pivots, n)
        labels = verify_chart(short, short_other, n, stats, check_individual=False)
        for side, matrix in ((1, raw), (-1, true_other)):
            for c in oriented_circuits(matrix, n):
                if min(c, default=0) >= 0:
                    top = max(c)
                    theta = F(1, 16*(1+isqrt(n-1)))
                    for i, v in enumerate(c):
                        if v >= theta*top/2:
                            assert labels[i] == side
                            stats['true_circuit_visible_slots'] += 1
        assert 2*n*error < epsilon and tau*(2*n+1) == F(1, 32*(1+isqrt(n-1)))
    return dict(stats)


def real_quotes():
    from research.stage36.calibration_registers import ColdRegisterChart
    records = []
    with patch('research.stage25.calibration.precision', precision):
        for side in (1, -1):
            n, height = 4, 180
            tiny = F(1, 1 << height)
            rows = ((F(1), side*tiny, side*tiny, F(1)),)
            chart = ColdRegisterChart(rows, (3,), test_height=512)
            prices = ((0,)*n, (-720, 0, 0, -720), (720, 0, 0, 720),
                      (height-1, 0, 0, height-1), (height+1, 0, 0, height+1))
            stats = Counter()
            replies = []
            for p in prices:
                while True:
                    stats['quote_attempts'] += 1
                    try:
                        reply = chart.reply(p)
                    except Restart:
                        stats['learning_restarts'] += 1
                    else:
                        break
                check_chart(chart, reply, chart.scales)
                check_chart(chart, reply, tuple(F(2)**(-v) for v in p))
                labels = verify_chart(reply[0], reply[1], n, stats, check_individual=False)
                # On these dyadic rank-one inputs the common demand normalization is exact.
                for h, matrix in ((1, rows), (-1, dual_rows(rows, (3,), n))):
                    for c in oriented_circuits(matrix, n):
                        if min(c, default=0) < 0:
                            continue
                        magnitudes = tuple(v*F(2)**(-h*p[i]) for i, v in enumerate(c))
                        top = max(magnitudes)
                        for i, v in enumerate(magnitudes):
                            if 4*v >= top:
                                assert labels[i] == h
                                stats['original_scaled_visible_slots'] += 1
                replies.append({'price':p, 'labels':labels})
            assert stats['learning_restarts'] == 1 and chart.learned == [(1,)]
            assert replies[-1]['labels'] == (side,)*n
            records.append({'side':side,'from_empty_history_and_zero_price':True,
                            'counts':dict(stats),'replies':replies,
                            'scope':'permitted actual calibration quotes; not a full funded tree'})
    return records


def funded_markets():
    from research.stage29 import pay
    from research.stage36.calibration_registers import ColdRegisterChart

    stats = Counter()
    charts = []

    def combined_labels(chart, price):
        # These two tiny exact LPs have no learning interruption.  A genuine
        # interruption would have to restart the funded tree, not silently resume.
        reply = chart.reply(price)
        check_chart(chart, reply, tuple(F(2)**(-p) for p in price))
        labels = verify_chart(reply[0], reply[1], chart.n, stats, check_individual=False)
        assert chart.spec.gap_budget == 0
        stats['combined_quotes'] += 1
        return labels, reply

    def new_chart(*args, **kwargs):
        chart = ColdRegisterChart(*args, **kwargs)
        assert not chart.learned and not chart.decoded
        charts.append(chart)
        combined_labels(chart, (0,)*chart.n)
        stats['initial_zero_quotes'] += 1
        return chart

    with patch('research.stage25.calibration.precision', precision), \
         patch.object(pay, 'ModularMotherChart', new_chart), \
         patch.object(pay, 'soft_labels', combined_labels):
        results = [pay.real_tree(side) for side in (-1, 1)]
    assert [r['certificate'] for r in results] == ['infeasible', 'feasible']
    assert sum(r['actual_quotes'] for r in results)+2 == stats['joint_lps']
    assert all(not chart.learned for chart in charts)
    return {'markets': results, 'counts': dict(stats),
            'scope': 'Actual cold small funded markets with the new decoder, fresh triangles, one coverage LP per quote, and original-matrix certificates; fanouts are finite test parameters.'}


def checks():
    return {'finite_paired_charts':finite_charts(),
            'perturbed_true_charts':perturbation_checks(),
            'real_lp_quotes':real_quotes(),
            'funded_markets':funded_markets(),
            'production_short_lp_calls_per_quote':1,
            'short_lp_bit_cost_exponent':5,
            'scope':'Exact finite LP optima and actual calibration quotes; generic complexity uses the written polynomial LP implementation.'}


if __name__ == '__main__':
    print(json.dumps(checks(),ensure_ascii=False,sort_keys=True))
