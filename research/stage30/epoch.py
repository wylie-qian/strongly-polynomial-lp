"""Exact checks of price translation and witness anchors across calibration epochs."""

from copy import deepcopy
from fractions import Fraction as F
from math import lcm
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage17.check_matrix_progress import basis_tableau, cocircuit, nonnegative
from research.stage25.calibration import Restart
from research.stage26.basis import ShadowChart, check_chart, exact_labels, pow2
from research.stage28.epoch import PrefixArchive, SeparatedMotherChart, stronger_upper
from research.stage30.rates import schedule_parameters
from research.stage29.rates import six_slot


def shortest_potentials(n, bounds):
    """Solve directed difference constraints with exact strict endpoints."""
    denominator = lcm(*(value.denominator for value, _ in bounds.values()))
    margin = F(1, 2*n*denominator)
    edges = [(start, end, value - strict*margin)
             for (start, end), (value, strict) in bounds.items()]
    distances = [F(0)] * n
    for _ in range(n-1):
        previous = distances.copy()
        for start, end, value in edges:
            distances[end] = min(distances[end], previous[start] + value)
    if any(distances[end]-distances[start] > value for start, end, value in edges):
        return None
    return tuple(distances)


class PriceArchive:
    """The stored bins use market prices, with minor keys tagged by physical slot."""

    def __init__(self, n):
        self.n = n
        self.prefix = PrefixArchive(audit=True)

    def keys(self):
        return dict.fromkeys(key for key, _, _ in self.prefix.keys)

    def append(self, rows, values, price, spec, reference, translation, side=1):
        tagged = [{slot: ((key, slot, side), sign) for slot, (key, sign) in row.items()}
                  for row in rows]
        effective = {(key, slot, side): values[key]-side*translation[slot]
                     for row in rows for slot, (key, _) in row.items()}
        self.prefix.append(tagged, effective, tuple(side*p for p in price), spec,
                           (reference, None, side))

    def accepts(self, values, translation):
        effective = {(key, i, h): values[key]-h*translation[i]
                     for key, i, h in self.prefix.keys if i is not None}
        return self.prefix.accepts(effective)

    def transport(self, values):
        edges = {}

        def add(edge, endpoint, strict):
            bound = F(endpoint), strict
            edges[edge] = stronger_upper(edges.get(edge, bound), bound)

        for ((left, i, h), (right, j, other)), (lower, upper) in self.prefix.ranges.items():
            assert h == other
            forward = (i, j) if h > 0 else (j, i)
            delta = values[left]-values[right]
            add(forward, upper[0]-delta, upper[1])
            if lower is not None:
                add(forward[::-1], delta-lower[0], lower[1])
        translation = shortest_potentials(self.n, edges)
        if translation is not None:
            assert self.accepts(values, translation)
        return translation


class MarketFrame:
    """Only an actual refused query may teach the calibrator a new minor."""

    def __init__(self, matrix):
        self.chart = SeparatedMotherChart(matrix, (0, 1))
        self.zero = (0,) * self.chart.n
        self.translation = self.zero
        self.archive = PriceArchive(self.chart.n)
        self.attempts = []
        self.successes = []
        self.transport_events = []

    def reply(self, price):
        while True:
            internal = translate_prices(price, self.translation)
            self.attempts.append((price, internal))
            try:
                short = self.chart.reply(internal)
            except Restart:
                keys = self.archive.keys()
                values_available = self.chart.ask(keys, learn=False)
                old_passes = values_available and self.archive.accepts(self.chart.decoded, self.zero)
                translated = self.archive.transport(self.chart.decoded) if values_available else None
                self.transport_events.append((self.chart.learned[-1], old_passes, translated))
                if translated is None:
                    self.archive = PriceArchive(self.chart.n)
                    translated = self.zero
                self.translation = translated
                continue
            check_chart(self.chart, short, self.chart.scales)
            labels = exact_labels(short[0], short[2], self.chart.eps)
            stencil = self.chart.stored_triangle
            self.archive.append(stencil[0], self.chart.decoded, price, self.chart.spec,
                                self.chart.reference_key, self.translation)
            self.successes.append((price, short, labels, stencil))
            return short, labels


def translate_prices(price, translation):
    return tuple(p + x for p, x in zip(price, translation, strict=True))


def longest_prefix(snapshots, chart):
    """Search nested archive versions after a real calibration restart."""
    lower, upper = 0, len(snapshots)-1
    best = (0,) * chart.n
    while lower < upper:
        middle = (lower+upper+1)//2
        archive = snapshots[middle]
        fit = archive.transport(chart.decoded) if chart.ask(archive.keys(), learn=False) else None
        if fit is None:
            upper = middle-1
        else:
            lower, best = middle, fit
    return lower, best


def check_real_transport():
    cases = []
    for polarity in (1, -1):
        target = polarity * pow2(-5200)
        matrix = ((1, 0, 1, 1, target), (0, 1, 1, 1 + pow2(-320), 0))
        session = MarketFrame(matrix)
        chart = session.chart
        assert not chart.learned and not chart.decoded and not session.attempts
        first, _ = session.reply(session.zero)
        assert len(chart.learned) == 1
        key = chart.learned[0]
        initial_proxy = chart.decoded[key]
        balance = initial_proxy-chart.decoded[chart.reference_key]
        assert balance.denominator == 1
        _, labels = session.reply((0, 0, 0, 0, int(balance)))
        assert labels[4] == polarity
        old_history = session.successes.copy()
        archived_before = session.archive
        # The two columns are already visible in the returned zero-price table.
        steer = {i for i in range(chart.n) if i not in first[2]
                 and max(abs(row[i]) for row in first[0]) >= 1}
        assert steer == {2, 3}
        next_price = tuple(-chart.spec.gap_budget-1 if i in steer else 0 for i in range(chart.n))
        session.reply(next_price)
        assert len(chart.learned) == 2 and chart.learned[-1] == (2, 3)
        assert chart.decoded[key] != initial_proxy and session.archive is archived_before
        _, unchanged_price_passes, translation = session.transport_events[-1]
        assert not unchanged_price_passes and translation is not None and any(translation)
        assert session.attempts[-2][0] == session.attempts[-1][0] == next_price
        assert len(session.attempts) == 5 and len(session.successes) == 3

        replay_count = 0
        for price, expected, labels, stencil in old_history:
            chart.stored_triangle = stencil
            replay = chart.reply(translate_prices(price, translation))
            assert replay == expected
            assert exact_labels(replay[0], replay[2], chart.eps) == labels
            replay_count += 1

        # One true raw circuit survives all three actual market prices and the translation.
        if polarity > 0:
            witness = tuple(F(value) for value in matrix[0])
            cofactors = {i: tuple(sorted((1, i))) for i in (0, 2, 3, 4)}
        else:
            witness = (-target, F(0), F(0), F(0), F(1))
            assert all(sum(a*b for a, b in zip(row, witness, strict=True)) == 0 for row in matrix)
            cofactors = {0: (1, 4), 4: chart.reference_key}
        assert min(witness) == 0 and witness[-1] > 0
        assert all(abs(chart.raw[minor]) == witness[i] for i, minor in cofactors.items())
        demands = {i: (chart.decoded[minor]-polarity*translation[i])//1
                   for i, minor in cofactors.items()}
        visible = 0
        for price, _, labels, _ in session.successes:
            scores = {i: value-polarity*price[i] for i, value in demands.items()}
            winners = [i for i, score in scores.items() if score == max(scores.values())]
            assert all(labels[i] == polarity for i in winners)
            visible += len(winners)

        a = tuple(-x for x in matrix[1][:-1])
        b = tuple(F(x)/target for x in matrix[0][:-1])
        if polarity > 0:
            point = F(1)
            assert all(ai*point <= bi for ai, bi in zip(a, b, strict=True))
            certificate = 'feasible_point'
        else:
            y = (1, 0, 0, 0)
            assert min(y) >= 0 and sum(yi*ai for yi, ai in zip(y, a, strict=True)) == 0
            assert sum(yi*bi for yi, bi in zip(y, b, strict=True)) < 0
            certificate = 'farkas_multiplier'
        cases.append({'certificate': certificate, 'actual_quote_attempts': len(session.attempts),
                      'successful_quotes': len(session.successes), 'learned': chart.learned,
                      'identical_replayed_short_graphs': replay_count, 'winner_labels': visible,
                      'changed_proxy': (str(initial_proxy), str(chart.decoded[key])),
                      'translation': tuple(map(str, translation))})
    return cases


def check_transport_obstruction():
    # The first four columns have a nontrivial projective cross ratio. The two
    # visible unit columns at the end expose a later cancellation minor.
    a, u = pow2(-10400), pow2(-640)
    matrix = ((1, 0, a, 1, 1, 1), (0, 1, 1, 1, 1, 1+u))
    session = MarketFrame(matrix)
    chart = session.chart
    chart.short.base_residual = 32
    first, _ = session.reply(session.zero)
    assert len(chart.learned) == 1 and chart.learned[0] == (1, 2)
    initial = chart.decoded[1, 2]
    assert initial.denominator == 1
    compatible_prefix = deepcopy(session.archive)
    session.reply((0, 0, int(initial), 0, 0, 0))
    old = session.archive
    old_values = dict(chart.decoded)
    steer = {i for i in range(chart.n) if i >= 4 and i not in first[2]
             and max(abs(row[i]) for row in first[0]) >= 1}
    assert steer == {4, 5}
    session.reply(tuple(-chart.spec.gap_budget-1 if i in steer else 0 for i in range(chart.n)))
    assert len(chart.learned) == 2 and chart.learned[-1] == (4, 5)
    assert session.transport_events[-1][1:] == (False, None) and session.archive is not old
    assert len(session.attempts) == 5 and len(session.successes) == 3

    # The four independent finite bins record this cycle up to one grid unit per edge.
    def cross_ratio(values):
        return values[1, 2]-values[1, 3]-values[0, 2]+values[0, 3]

    grid = pow2(-chart.spec.grid_bits)
    cycle = [((1, 2), 2, 0, 1), ((1, 3), 3, 0, -1),
             ((0, 2), 2, 1, -1), ((0, 3), 3, 1, 1)]
    lower_sum, upper_sum = F(0), F(0)
    for key, i, j, direction in cycle:
        lower, upper = old.prefix.ranges[((key, i, 1), (chart.reference_key, j, 1))]
        assert lower is not None
        lower_sum += lower[0] if direction > 0 else -upper[0]
        upper_sum += upper[0] if direction > 0 else -lower[0]
    assert upper_sum-lower_sum <= 4*grid
    assert lower_sum <= cross_ratio(old_values) <= upper_sum
    assert chart.ask(old.keys(), learn=False)
    changed = cross_ratio(chart.decoded)
    assert changed < lower_sum or changed > upper_sum
    discrepancy = changed-cross_ratio(old_values)
    prefix_length, translation = longest_prefix((PriceArchive(chart.n), compatible_prefix, old), chart)
    assert prefix_length == 1
    price, expected, z, stencil = session.successes[0]
    chart.stored_triangle = stencil
    replay = chart.reply(translate_prices(price, translation))
    assert replay == expected and exact_labels(replay[0], replay[2], chart.eps) == z
    return {'actual_quote_attempts': len(session.attempts), 'successful_quotes': len(session.successes),
            'real_learning_indices': chart.learned, 'historical_cycle_change': str(discrepancy),
            'division_grid': str(grid), 'transport_rejected': True,
            'longest_compatible_quote_prefix': prefix_length}


def check_restrictions():
    # x >= 1, x <= 2, 2x >= 2, with the homogeneous coordinate first.
    rows = ((1, -1, 2, -2), (0, 1, -1, 2))
    witness = (F(1), F(0), F(1), F(0))
    anchors = [cocircuit(rows, (i,), 4) for i in (1, 3)]
    assert anchors[0] != anchors[1]
    assert all(nonnegative(tuple(map(F, v)), 0) == witness for v in anchors)

    initial = ShadowChart(rows, (0, 1))
    reply = initial.reply((0, 0, 0, 0))
    check_chart(initial, reply, initial.scales)
    assert exact_labels(reply[0], reply[2], initial.eps)[0] == 1
    # Successful deletions keep the same circuit while quotient row order changes.
    positive = []
    for zeros in ((1,), (1, 3)):
        slots = [i for i in range(4) if i not in zeros]
        table = basis_tableau(rows, (zeros[-1], 0))
        assert all(table[1][i] == 0 for i in zeros)
        restricted = ShadowChart((tuple(table[1][i] for i in slots),), (0,))
        for step in (0, 1, 2):
            price = (0,) + (step,)*(len(slots)-1)
            short = restricted.reply(price)
            check_chart(restricted, short, restricted.scales)
            z = exact_labels(short[0], short[2], restricted.eps)
            winners = [j for j, i in enumerate(slots) if witness[i] and price[j] == 0]
            assert all(z[j] == 1 for j in winners)
            positive.append(1)
    # Deleting the second slack too forces x=1 and x=2. The remaining space is {0}.
    assert basis_tableau(rows, (1, 2)) is not None
    dual = ShadowChart(((1,),), (0,))
    result = dual.reply((0,))
    last = tuple(-h for h in exact_labels(result[0], result[2], dual.eps))
    assert last == (-1,)
    a, b, y = (1, -1, 1, -1), (1, -1, 2, -2), (1, 0, 0, 1)
    assert sum(ai*yi for ai, yi in zip(a, y, strict=True)) == 0
    assert sum(bi*yi for bi, yi in zip(b, y, strict=True)) == -1
    return {'mother_anchors': anchors, 'positive_restricted_quote_replies': len(positive),
            'infeasible_final_restriction': last, 'farkas_multiplier': y}


def checks():
    strict = shortest_potentials(2, {(0, 1): (F(0), True), (1, 0): (F(0), False)})
    assert strict is None
    weak = shortest_potentials(2, {(0, 1): (F(0), False), (1, 0): (F(0), False)})
    assert weak == (0, 0)
    spec = ShadowChart(((1, 1),), (0,)).spec
    flipped = PriceArchive(2)
    flipped.append(({0: ('left', 1), 1: ('right', 1)},),
                   {'left': F(0), 'right': F(0)}, (0, 0), spec, 'left', (0, 0), side=-1)
    assert flipped.transport({'left': F(0), 'right': F(2)}) == (0, -2)
    exponent = schedule_parameters()[0].exponent
    costs = {model: six_slot(model, exponent, periods=1) for model in ('mixed', 'market_bits')}
    assert costs['mixed']['total'] == '42.274725275'
    assert costs['market_bits']['total'] == '42.274726275'
    return {'price_frame': check_real_transport(), 'cycle_obstruction': check_transport_obstruction(),
            'restricted_witness': check_restrictions(), 'conditional_costs': costs}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True, default=str))
