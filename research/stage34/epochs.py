"""Exact plural-label cone certificates and phased real calibration checks."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import isqrt, prod
from pathlib import Path
from random import Random
import sys
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage25.calibration import Restart, determinant
from research.stage26.basis import ShadowChart, check_chart, pow2
from research.stage28.epoch import SeparatedMotherChart
from research.stage31.epoch import check_original_lp, labels_of
from research.stage32.rates import schedule
from research.stage32.recovery import solve_equalities
from research.stage32.transfer import phase_parameters
from research.stage33.epochs import ActualHistory, singleton_constraints
from research.stage33.rates import support_schedule


def visibility_margin(size):
    return F(1, 8 * (1 + isqrt(size - 1)))


@dataclass(frozen=True)
class Row:
    slot: int
    gains: tuple

    def value(self, weights):
        return sum(weight * weights[i] for i, weight in self.gains)


def raw_rows(quote, component, side):
    margin = visibility_margin(len(quote.scales))
    good = [i for i in component if quote.labels[i] == side]
    return tuple(Row(i, tuple((j, margin**2 * (quote.scales[j] / quote.scales[i])**(2 * side))
                               for j in good))
                 for i in component if quote.labels[i] != side)


def matrix_for(slots, policy):
    order = {slot: i for i, slot in enumerate(slots)}
    result = [[F(0)] * len(slots) for _ in slots]
    for slot in slots:
        row = policy[slot]
        assert row.slot == slot
        for j, value in row.gains:
            if j not in order:
                return None
            result[order[slot]][order[j]] += value
    return result


def contracting_policy(slots, policy):
    """Check the exact positive resolvent of one proposed closed row choice."""
    matrix = matrix_for(slots, policy)
    if matrix is None:
        return None
    system = [[F(int(i == j)) - a for j, a in enumerate(row)] for i, row in enumerate(matrix)]
    if not determinant(system):
        return None
    values = solve_equalities(system, [1] * len(slots), len(slots))
    if min(values) <= 0:
        return None
    candidate = dict(zip(slots, values, strict=True))
    assert all(policy[i].value(candidate) == candidate[i] - 1 for i in slots)
    return candidate


def closed_rows(slots, constraints, weights):
    """Largest closed contracting subset for a given positive gauge."""
    live = set(slots)
    assert all(weights[i] > 0 for i in live)
    good = [row for row in constraints if row.value(weights) < weights[row.slot]]
    while True:
        policy = {row.slot: row for row in good
                  if row.slot in live and all(j in live for j, _ in row.gains)}
        if len(policy) == len(live):
            return policy
        live = set(policy)


def cone_support_of_rows(size, rows):
    """Exact vertex enumeration for small test cones; production uses certificates."""
    inequalities = [[F(-int(i == j)) for j in range(size)] for i in range(size)]
    for row in rows:
        coefficients = [F(int(i == row.slot)) for i in range(size)]
        for j, gain in row.gains:
            coefficients[j] -= gain
        inequalities.append(coefficients)
    seen = set()
    for bases in combinations(inequalities, size - 1):
        system = [[1] * size, *bases]
        if not determinant(system):
            continue
        answer = solve_equalities(system, [1] + [0] * (size - 1), size)
        if all(sum(a * b for a, b in zip(row, answer, strict=True)) <= 0 for row in inequalities):
            seen.update(i for i, value in enumerate(answer) if value > 0)
    return seen


def check_policy_equivalence():
    rng = Random(3401)
    counts = Counter()
    for size in range(2, 5):
        slots = tuple(range(size))
        for _ in range(32):
            rows = tuple(Row(i, tuple((j, F(value, 4)) for j, value in enumerate(coefficients)
                                      if value))
                         for i in slots for _ in range(rng.randrange(1, 3))
                         for coefficients in [[0 if i == j else rng.randrange(9) for j in slots]])
            zero = tuple(sorted(set(slots) - cone_support_of_rows(size, rows)))
            if not zero:
                counts['all_positive'] += 1
                continue
            choices = ([row for row in rows if row.slot == i and all(j in zero for j, _ in row.gains)]
                       for i in zero)
            found = None
            for selection in product(*choices):
                policy = dict(zip(zero, selection, strict=True))
                if (values := contracting_policy(zero, policy)) is not None:
                    found = values
                    break
            assert found is not None
            gauges = {i: found.get(i, F(1)) for i in slots}
            assert set(closed_rows(slots, rows, gauges)) == set(zero)
            counts['all_zero' if len(zero) == size else 'some_zero'] += 1
    split = (Row(0, ((1, F(1, 2)),)), Row(0, ((2, F(10)),)),
             Row(1, ((0, F(1, 2)),)), Row(2, ((3, F(2)),)), Row(3, ((2, F(2)),)))
    assert cone_support_of_rows(4, split) == {2, 3}
    assert set(closed_rows(range(4), split, dict.fromkeys(range(4), F(1)))) == {0, 1}
    counts['some_zero'] += 1
    return dict(counts)


def positive_raw_square(quotes, component, side, vector):
    weights = {i: vector[i]**2 for i in component}
    for quote in quotes:
        assert all(weights[row.slot] <= row.value(weights) for row in raw_rows(quote, component, side))


def false_side_feasible(era, component, group_a, group_b):
    early = tuple(q for q in era if q.labels[group_a[0]] == -1)
    late = tuple(q for q in era if q.labels[group_b[0]] == -1)
    assert early
    upper = min(row.value({i: F(1) for i in group_a})
                for q in early for row in raw_rows(q, component, -1) if row.slot in group_b)
    lower = max((1 / row.value({i: F(1) for i in group_b})
                 for q in late for row in raw_rows(q, component, -1) if row.slot in group_a),
                default=F(0))
    assert 0 <= lower < upper
    weights = {i: F(1) for i in group_a}
    weights.update({i: (lower + upper) / 2 for i in group_b})
    weights[0] = min(row.value(weights) for q in era for row in raw_rows(q, component, -1)
                     if row.slot == 0) / 2
    assert min(weights.values()) > 0
    assert all(weights[row.slot] <= row.value(weights) for q in era for row in raw_rows(q, component, -1))


def check_plural_quotes():
    tiny, epsilon = pow2(-50000), pow2(-3000)
    rows = ((1, tiny, tiny, F(1, 32), F(1, 32), 0, 0, 0, 0),
            (0, 0, 0, 0, 0, 1, 0, 1, 1), (0, 0, 0, 0, 0, 0, 1, 1, 1 + epsilon))
    run = ActualHistory(rows, (0, 5, 6))
    chart = run.chart
    zero = (0,) * chart.n
    assert not run.events and not chart.learned and run.quote(zero) is None
    first = run.quote(zero)
    key = (1, 5, 6)
    old = int(chart.decoded[key])
    balance = (0, old + 6, old + 6, 0, 0, 0, 0, 0, 0)
    second = run.quote(balance)
    steer = (*balance[:7], *(-chart.spec.gap_budget - 1,) * 2)
    assert run.quote(steer) is None and chart.learned == [key, (0, 7, 8)]
    third = run.quote(steer)
    new = int(chart.decoded[key])
    last = run.quote((0, new + 5, new + 5, 1, 1, 0, 0, 0, 0))
    assert (old, new) == (-2896, -46336)
    eras = (first, second), (third, last)
    actual = (*eras[0], *eras[1])
    component = tuple(range(5))
    group_a, group_b = (1, 2), (3, 4)
    assert [q.labels[:5] for q in actual] == [(1, -1, -1, 1, 1)] * 3 + [(1, 1, 1, -1, -1)]
    assert singleton_constraints(actual, component, -1) == ({}, set())
    for era in eras:
        false_side_feasible(era, component, group_a, group_b)
    positive_raw_square(actual, component, 1, rows[0])
    weights = {i: second.scales[i]**2 for i in component}
    constraints = tuple(row for q in actual for row in raw_rows(q, component, -1))
    policy = closed_rows(component, constraints, weights)
    assert set(policy) == set(component) and contracting_policy(component, policy) is not None
    assert max(row.value(weights) / weights[i] for i, row in policy.items()) < F(1, 16)
    a_sum = sum((last.scales[i] / second.scales[i])**2 for i in group_a)
    b_sum = sum((second.scales[j] / last.scales[j])**2 for j in group_b)
    assert visibility_margin(chart.n)**4 * a_sum * b_sum < F(1, 1000)
    assert check_original_lp(rows, 0, point=(0, 0)) == 'primal_point'
    return {'full_prefix': run.events, 'false_side_good_labels_per_quote': 2,
            'no_singleton_edges': True, 'each_epoch_has_positive_false_candidate': True,
            'matrix_contraction_bound': '1/16', 'two_quote_gain_product_bound': '1/1000',
            'full_original_component_certified': list(component), 'certificate': 'primal_point'}


def check_same_observations():
    hidden, epsilon = pow2(-10400), pow2(-640)
    runs = []
    for side in (1, -1):
        rows = ((1, side * hidden, 0, 0, 0, 0),
                (0, 0, 1, 0, 1, 1), (0, 0, 0, 1, 1, 1 + epsilon))
        chart = SeparatedMotherChart(rows, (0, 2, 3))
        chart.short.base_residual = 32
        history = []

        def observe(price):
            try:
                short = chart.reply(price)
            except Restart:
                history.append((price, chart.learned[-1], None, None, None))
                return
            history.append((price, None, short, tuple(chart.scales), labels_of(chart, short)))

        assert not chart.learned and not history
        zero = (0,) * chart.n
        observe(zero)
        observe(zero)
        old = int(chart.decoded[1, 2, 3])
        between = (0, 2 * old, 0, 0, 0, 0)
        steer = (0, 0, 0, 0, *(-chart.spec.gap_budget - 1,) * 2)
        for price in (between, steer, steer, between):
            observe(price)
        assert chart.learned == [(1, 2, 3), (0, 4, 5)]
        result = check_original_lp(rows, 0, point=(0, 0) if side > 0 else None,
                                   y=(0, 1, 0, 0, 0, 0))
        witness = {0: 1, 1: hidden} if side > 0 else {0: hidden, 1: 1}
        observations = tuple((p, learned, labels) for p, learned, _, _, labels in history)
        raw = tuple(d for _, _, _, d, _ in history if d is not None)
        good = [item for item in history if item[2] is not None]
        quotients = tuple(chart.raw.items())
        positive_raw_square((SimpleNamespace(scales=d, labels=z) for _, _, _, d, z in good),
                            (0, 1), side, witness)
        runs.append((observations, raw, tuple(s for _, _, s, _, _ in history),
                     {k: abs(v) for k, v in quotients}, result))
    assert runs[0][:-1] == runs[1][:-1]
    return {'shared_attempts_each': 6, 'raw_scales_and_short_tables_identical': True,
            'opposite_certificates': [r[-1] for r in runs], 'full_prefix_without_tables': runs[0][0]}


class DominantScaleChart(ShadowChart):
    """Resolve the exact unit and dominant monomial classes used by the panel example."""

    def __init__(self, rows, reference):
        super().__init__(rows, reference)
        self.anchors = []
        self.tolerance = pow2(-self.spec.grid_bits - 8)
        self.next_proxy = self.spec.cutoff + 10

    def matches(self, value, anchor):
        return abs(value - anchor) <= self.tolerance * anchor

    def batch(self, rows):
        keys = dict.fromkeys([self.reference_key, *(key for row in rows for key, _ in row.values())])
        for key in keys:
            if key in self.decoded:
                continue
            value = abs(self.raw[key])
            if self.matches(value, F(1)):
                self.decoded[key] = F(0)
                continue
            existing = next((p for anchor, p in self.anchors if self.matches(value, anchor)), None)
            if existing is not None:
                self.decoded[key] = existing
                continue
            assert value < F(1, 8) * prod(anchor for anchor, _ in self.anchors)
            self.anchors.append((value, F(-self.next_proxy)))
            self.next_proxy *= 16
            self.learned.append(key)
            self.decoded = {}
            self.stored_triangle = None
            raise Restart

def check_panel_cadence():
    # Two genuine rows and two genuine columns, plus an unperturbed row and column.
    active = (1, 2)
    exponents = {ij: power for ij, power in zip(product(active, repeat=2), (128, 512, 2048, 8192), strict=True)}
    rows = tuple(tuple(int(i == j) for j in range(3)) + tuple(1 + pow2(-exponents[i, j])
                 if (i, j) in exponents else F(1) for j in range(3)) for i in range(3))
    chart = DominantScaleChart(rows, (0, 1, 2))
    history = []
    assert not chart.learned and chart.stored_triangle is None
    cold = (0,) * chart.n
    short = chart.reply(cold)
    check_chart(chart, short, chart.scales)
    history.append((cold, None, short[3]))
    limit = 2 * (chart.spec.cutoff + 10) * 16 ** len(exponents)
    for number, ((i, j), power) in enumerate(exponents.items(), 1):
        basis = tuple(3 + j if k == i else k for k in range(3))
        price = tuple(-limit if k in basis else 0 for k in range(chart.n))
        try:
            chart.reply(price, trial_basis=basis)
        except Restart:
            assert chart.stored_triangle is None and len(chart.learned) == number
            assert chart.matches(chart.anchors[-1][0], pow2(-power))
            history.append((price, chart.learned[-1], None))
        else:
            raise AssertionError('a trial raised no request at the next scale')
        short = chart.reply(price, trial_basis=basis)
        check_chart(chart, short, chart.scales)
        assert short[3] == basis and len(chart.learned) == number
        history.append((price, None, short[3]))
    assert chart.counters['fixed_hits'] == 4
    return {'full_prefix': history, 'learning_events_separated_by_successes': len(chart.learned)}


def checks():
    rates = {k: phase_parameters(k)[0].exponent for k in (5, 6)}
    clocks = {model: {str(roots): schedule(model, rates, roots)['total'] for roots in (4, 5, 6)}
              for model in ('mixed', 'market_bits')}
    reduced = support_schedule(F(24, 25), rates)
    assert (reduced['mixed'], reduced['market_bits']) == ('41.006090601', '41.057315588')
    assert all(F(clocks[model]['5']) > F(reduced[model]) for model in clocks)
    return {'policy_tests': check_policy_equivalence(), 'plural_real_quotes': check_plural_quotes(),
            'identical_observations': check_same_observations(), 'panel_cadence': check_panel_cadence(),
            'stage33_clocks': clocks, 'reduced_support': reduced, 'peak': '20.25'}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
