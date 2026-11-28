"""Exact raw-scale projections and side certificates across actual restarts."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from functools import total_ordering
from itertools import product
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage25.calibration import Restart
from research.stage26.basis import multiplicative_bounds, pow2
from research.stage28.epoch import SeparatedMotherChart
from research.stage31.epoch import check_original_lp, labels_of
from research.stage32.drift import project_labels, require_band
from research.stage32.rates import schedule
from research.stage32.recovery import duality_rows
from research.stage32.transfer import phase_parameters


def cmp(left, right):
    return (left > right) - (left < right)


def compare_power(exponent, bound):
    """Compare 2**exponent with a positive raw scalar without expanding wide powers."""
    assert exponent >= 0 and bound > 0
    if bound < 1:
        return 1
    value = 1
    for bit in bin(exponent)[2:]:
        value = value * value * (2 if bit == '1' else 1)
        if value > bound:
            return 1
    return cmp(value, bound)


@total_ordering
@dataclass(frozen=True, eq=False)
class Weight:
    """The positive number raw * 2**exponent, stored without its wide power."""

    exponent: int = 0
    raw: F = F(1)

    def __mul__(self, other):
        return Weight(self.exponent + other.exponent, self.raw * other.raw)

    def compare(self, other):
        gap = self.exponent - other.exponent
        if gap < 0:
            return -other.compare(self)
        return compare_power(gap, other.raw / self.raw)

    def __eq__(self, other):
        return self.compare(other) == 0

    def __lt__(self, other):
        return self.compare(other) < 0


def set_min(edges, edge, weight):
    if edge not in edges or weight < edges[edge]:
        edges[edge] = weight


def known_paths(size, edges):
    """Exact multiplicative shortest paths on one feasible quote graph."""
    bounds = {(i, i): (F(1), 0) for i in range(size)}
    for edge, weight in edges.items():
        set_min(bounds, edge, (weight, 1))
    for k in range(size):
        for i, j in product(range(size), repeat=2):
            if (i, k) in bounds and (k, j) in bounds:
                x, a = bounds[i, k]
                y, b = bounds[k, j]
                set_min(bounds, (i, j), (x * y, a + b))
    assert all(bounds[i, i] == (1, 0) for i in range(size))
    assert all(length < size for _, length in bounds.values())
    return {edge: weight for edge, (weight, _) in bounds.items()}


def relax(vertices, edges, one, rounds):
    values = dict.fromkeys(vertices, one)
    for _ in range(rounds):
        following = values.copy()
        for (i, j), weight in edges.items():
            set_min(following, j, values[i] * weight)
        values = following
    return values


def common_potentials(vertices, edges):
    values = relax(vertices, edges, Weight(), len(vertices) - 1)
    if any(values[j] > values[i] * w for (i, j), w in edges.items()):
        return None
    return values


def restrict_projection(graph, support, slack=1, witness=None, radius=None):
    edges = {}
    for i, j in product(support, repeat=2):
        if (i, j) in graph:
            ratio = F(1) if witness is None else F(witness[j], witness[i])
            edges[i, j] = graph[i, j] * Weight(slack, ratio)
        if radius is not None:
            set_min(edges, (i, j), Weight(radius - 1))
    return common_potentials(support, edges)


def observe_projection(graph, quote, side):
    for (i, j), raw in quote.paths.items():
        if side < 0:
            i, j = j, i
        difference = side * (quote.price[j] - quote.price[i])
        set_min(graph, (i, j), Weight(difference, raw))


def singleton_constraints(quotes, vertices, side, margin=F(1, 8)):
    edges, zero = {}, set()
    for quote in quotes:
        good = [i for i in vertices if quote.labels[i] == side and i not in zero]
        if not good:
            zero.update(vertices)
        elif len(good) == 1:
            j = good[0]
            for i in vertices:
                if quote.labels[i] != side:
                    gain = margin * (quote.scales[j] / quote.scales[i]) ** side
                    set_min(edges, (j, i), gain)
    return edges, zero


def possible_support(vertices, edges, zero=()):
    previous = relax(vertices, edges, F(1), len(vertices) - 1)
    impossible = set(zero)
    impossible.update(j for (i, j), w in edges.items() if previous[i] * w < previous[j])
    for _ in range(len(vertices) - 1):
        impossible.update(j for (i, j) in edges if i in impossible)
    live = tuple(i for i in vertices if i not in impossible)
    if live:
        admitted = {edge: weight for edge, weight in edges.items() if all(i in live for i in edge)}
        check = relax(live, admitted, F(1), len(live) - 1)
        assert all(check[j] <= check[i] * w for (i, j), w in admitted.items())
    return live


@dataclass(frozen=True)
class Quote:
    price: tuple
    labels: tuple
    scales: tuple
    edges: dict
    paths: dict


class ActualHistory:
    def __init__(self, rows, basis, residual=180):
        self.chart = SeparatedMotherChart(rows, basis)
        self.chart.short.base_residual = residual
        self.events = []

    def quote(self, price):
        learned = tuple(self.chart.learned)
        try:
            short = self.chart.reply(price)
        except Restart:
            assert tuple(self.chart.learned[:-1]) == learned
            self.events.append((price, None, self.chart.learned[-1]))
            return None
        assert tuple(self.chart.learned) == learned
        labels = labels_of(self.chart, short)
        self.events.append((price, labels, None))
        edges = {}
        rows, _ = self.chart.stored_triangle
        for row in rows:
            scores = self.chart.scores(row, price)
            t = max(scores, key=scores.get)
            for i in row:
                if i == t:
                    continue
                magnitude = abs(self.chart.raw[row[i][0]] / self.chart.raw[row[t][0]])
                lower, upper = multiplicative_bounds(scores[i] - scores[t], self.chart.spec)
                set_min(edges, (t, i), upper / magnitude)
                if lower is not None:
                    set_min(edges, (i, t), magnitude / lower)
        scales = tuple(self.chart.scales)
        assert all(scales[j] <= scales[i] * w for (i, j), w in edges.items())
        paths = known_paths(self.chart.n, edges)
        return Quote(price, labels, scales, edges, paths)


def raw_bad_band(quotes, support, witness, side):
    for quote in quotes:
        scores = {i: v * quote.scales[i] ** side for i, v in zip(support, witness, strict=True)}
        maximum = max(scores.values())
        assert all(value < maximum / 8 for i, value in scores.items() if quote.labels[i] != side)


def check_mixed_comparisons():
    matches = 0
    for exponent, p, q in product(range(-13, 14), range(1, 9), range(1, 7)):
        a = Weight(exponent, F(p, q))
        b = Weight(0, F(9, 7))
        assert a.compare(b) == cmp(pow2(exponent) * F(p, q), F(9, 7))
        matches += 1
    huge = (1 << 4096) + 17
    assert Weight(huge, F(3, 17)) > Weight(0, F(2) ** 73)
    assert Weight(-huge, F(17, 3)) < Weight(0, F(2) ** -73)
    assert Weight(huge + 9, F(7, 13)) == Weight(huge, F(7 * 512, 13))
    return matches + 3


def check_projection_equivalence():
    rng = Random(3301)
    counts = Counter()
    for size in (2, 3, 4, 5):
        for _ in range(90):
            side = rng.choice((-1, 1))
            support = tuple(sorted(rng.sample(range(size), rng.randrange(2, size + 1))))
            slack = rng.randrange(3)
            graph, direct = {}, {}
            total = rng.randrange(1, 5)
            for q in range(total):
                offsets = tuple(rng.randint(-5, 5) for _ in range(size))
                shifts = tuple(rng.randint(-6, 6) for _ in range(size))
                edges = {(i, j): pow2(shifts[j] - shifts[i] + rng.randrange(3))
                         for i, j in product(range(size), repeat=2) if i != j and rng.randrange(3)}
                quote = Quote(offsets, (), (), edges, known_paths(size, edges))
                observe_projection(graph, quote, side)
                start = (q + 1) * size
                for (i, j), raw in edges.items():
                    if side < 0:
                        i, j = j, i
                    direct[start + i, start + j] = Weight(0, raw)
                for i in support:
                    direct[i, start + i] = Weight(-side * offsets[i] + slack)
                    direct[start + i, i] = Weight(side * offsets[i])
            projected = restrict_projection(graph, support, slack)
            brute_graph = common_potentials(range(size * (total + 1)), direct)
            assert (projected is None) == (brute_graph is None)
            counts['feasible' if projected else 'infeasible'] += 1
    return dict(counts)


def check_real_raw_elimination():
    small, hidden = pow2(-3000), pow2(-50000)
    rows = ((1, hidden, F(1, 32), 0, 0, 0, 0), (0, 0, 0, 1, 0, 1, 1),
            (0, 0, 0, 0, 1, 1, 1 + small))
    run = ActualHistory(rows, (0, 3, 4))
    chart = run.chart
    zero = (0,) * chart.n
    key = (1, 3, 4)
    assert not run.events and not chart.learned and run.quote(zero) is None
    opening = run.quote(zero)
    old = int(chart.decoded[key])
    balanced = run.quote((0, old + 6, 0, 0, 0, 0, 0))
    steer = (*balanced.price[:5], *(-chart.spec.gap_budget - 1,) * 2)
    assert run.quote(steer) is None and chart.learned == [key, (0, 5, 6)]
    retry = run.quote(steer)
    new = int(chart.decoded[key])
    opening_next = run.quote((0, new + 5, 1, 0, 0, 0, 0))
    assert (old, new) == (-2896, -46336)
    stages = (opening, balanced), (retry, opening_next)
    support = (0, 1, 2)
    quotes = (*stages[0], *stages[1])
    assert [q.labels[:3] for q in quotes] == [(1, -1, 1)] * 3 + [(1, 1, -1)]
    for era in stages:
        assert possible_support(support, *singleton_constraints(era, support, -1)) == support
    negative, roots = singleton_constraints(quotes, support, -1)
    cycle = negative[1, 2] * negative[2, 1]
    assert F(1, 17) < cycle < F(1, 15)
    assert possible_support(support, negative, roots) == ()
    raw_bad_band(quotes, support, rows[0][:3], 1)
    history = tuple((q.price, q.labels) for q in quotes)
    pivots = (1, 1, 1, 2)
    assert project_labels((history,), (support,), (pivots,), -1, 1 << 17) is not None
    assert check_original_lp(rows, 0, point=(0, 0)) == 'primal_point'
    return {'full_prefix': run.events, 'old_new_proxy': (old, new),
            'negative_cycle_interval': ['1/17', '1/15'], 'negative_side_possible_physical_price_only': True,
            'negative_side_survives_each_era': True, 'certificate': 'primal_point'}


def check_raw_alignment_obstruction():
    hidden, small = pow2(-10400), pow2(-640)
    rows = ((1, hidden, 0, 0, 0, 0), (0, 0, 1, 0, 1, 1), (0, 0, 0, 1, 1, 1 + small))
    run = ActualHistory(rows, (0, 2, 3), residual=32)
    chart = run.chart
    zero = (0,) * chart.n
    key = (1, 2, 3)
    assert not run.events and not chart.learned and run.quote(zero) is None
    first = run.quote(zero)
    old = int(chart.decoded[key])
    second = run.quote((0, old, 0, 0, 0, 0))
    steer = (0, 0, 0, 0, *(-chart.spec.gap_budget - 1,) * 2)
    assert run.quote(steer) is None and chart.learned == [key, (0, 4, 5)]
    third = run.quote(steer)
    new = int(chart.decoded[key])
    fourth = run.quote((0, new, 0, 0, 0, 0))
    assert second.labels[:2] == fourth.labels[:2] == (1, 1)
    eras = (first, second), (third, fourth)
    after = {}
    for era in eras:
        local = {}
        for quote in era:
            observe_projection(local, quote, 1)
            observe_projection(after, quote, 1)
        assert restrict_projection(local, (0, 1)) is not None
    assert restrict_projection(after, (0, 1)) is None
    assert after[0, 1] * after[1, 0] * Weight(2) < Weight()
    history = tuple((q.price, q.labels) for q in (*eras[0], *eras[1]))
    require_band(history, (0, 1), {0: 1 << 16, 1: 1}, 1)
    assert check_original_lp(rows, 0, point=(0, 0)) == 'primal_point'
    return {'full_prefix': run.events, 'each_era_aligns': True, 'joint_raw_alignment': False,
            'joint_two_grid_label_witness': True, 'certificate': 'primal_point'}


def check_radius_obstruction():
    # Two opposite columns force y_0=y_1 in every nonnegative row combination.
    tiny = pow2(-4000)
    rows = ((1, 0, 1, -1, -1), (0, 1, -1, 1, 1 + tiny))
    run = ActualHistory(rows, (0, 1))
    assert not run.events and not run.chart.learned
    quote = run.quote((0,) * 5)
    assert not run.chart.learned and all((i, j) in quote.paths for i in range(5) for j in range(5))
    graph = {}
    observe_projection(graph, quote, 1)
    support = (0, 1, 4)
    vector = tuple(sum(row[j] for row in rows) for j in range(5))
    assert vector == (1, 1, 0, 0, tiny)
    witness = dict(enumerate(vector))
    assert restrict_projection(graph, support) is not None
    assert graph[0, 4] < Weight(1)
    assert restrict_projection(graph, support, witness=witness, radius=128) is None
    assert check_original_lp(rows, 0, point=(1,)) == 'primal_point'
    return {'full_prefix': run.events, 'support': support, 'required_demand_span': '>3998',
            'unbounded_real_projection': True, 'bounded_real_projection': False}


def check_auxiliary_chart():
    # For K=I and b=(1,lambda), the normalized primal side is a single vertex.
    t = F(1, 2)
    tiny = pow2(-4600)
    evaluate = duality_rows(((1, 0), (0, 1)), (1, tiny), 2)
    rows = evaluate(t)
    run = ActualHistory(rows, (3, 4))
    chart = run.chart
    start = (0,) * 5
    while (q := run.quote(start)) is None:
        assert len(chart.learned) < 3
    graph = {}
    observe_projection(graph, q, 1)
    support = (0, 1, 4)
    raw_bad_band((q,), support, (1, tiny, 1), 1)
    assert restrict_projection(graph, support) is not None
    assert any(q.labels[i] > 0 for i in support)
    return {'attempts': len(run.events), 'learned': chart.learned, 'positive_support': support}


def checks():
    rates = {k: phase_parameters(k)[0].exponent for k in (5, 6)}
    result = {k: {str(roots): schedule(k, rates, roots)['total'] for roots in (4, 5, 6)}
              for k in ('mixed', 'market_bits')}
    assert result == {
        'mixed': {'4': '40.173011001', '5': '41.173011001', '6': '42.173011001'},
        'market_bits': {'4': '40.224235988', '5': '41.224235988', '6': '42.224235988'},
    }
    return {'mixed_arithmetic_tests': check_mixed_comparisons(),
            'random_projection_tests': check_projection_equivalence(),
            'raw_elimination': check_real_raw_elimination(),
            'alignment_obstruction': check_raw_alignment_obstruction(),
            'radius_obstruction': check_radius_obstruction(), 'auxiliary': check_auxiliary_chart(),
            'root_budget_exponents': result, 'peak': '20.25'}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
