"""Exact checks for one-circuit difference constraints and stable calibration."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage26.basis import check_chart, exact_labels, pow2
from research.stage26.geometry import contraction_chart, determinant, dot
from research.stage28.epoch import (
    Restart, SeparatedMotherChart, UnsupportedScale, bounded_log_floor,
    dyadic_power_at_most, greedy_digits,
)
from research.stage28.threshold import PARAMETERS


def sign(value):
    return (value > 0) - (value < 0)


def simple_cycles(outgoing):
    """Enumerate circuits only for the small independent checks below."""
    def search(start, vertex, visited, path):
        for neighbor, edge in outgoing[vertex]:
            if neighbor == start:
                yield (*path, edge)
            elif neighbor > start and neighbor not in visited:
                yield from search(start, neighbor, (*visited, neighbor), (*path, edge))

    for start in range(len(outgoing)):
        yield from search(start, start, (start,), ())


def check_star_cycles():
    counts = Counter()
    n = 5
    for h, top in product((-1, 1), range(n)):
        outgoing = [[] for _ in range(n)]
        for tail, head in product(range(n), repeat=2):
            if tail == head:
                continue
            outgoing[tail].append((head, (tail, head, False)))
            if top in (tail, head):
                outgoing[tail].append((head, (tail, head, True)))
        for cycle in simple_cycles(outgoing):
            star = [(tail, head) for tail, head, special in cycle if special]
            assert len(star) <= 2
            coefficients = [0] * n
            for tail, head in star:
                coefficients[tail] -= h
                coefficients[head] += h
            assert sorted(a for a in coefficients if a) in ([], [-1, 1])
            counts['simple_cycles'] += 1
            counts['cycles_with_two_star_arcs'] += len(star) == 2
    return dict(counts)


def weight(row, known, grid):
    _, _, coefficients, constant, _ = row
    return (sum(a*b for a, b in zip(coefficients, known, strict=True)) + constant) / grid


def add_shortest_paths(size, rows, known, grid, q):
    """Find bounded rational potentials after giving each strict edge a margin."""
    margin = F(1, 2 * size * q * grid)
    edges = [(i, j, weight(row, known, grid) - (margin if strict else 0))
             for row in rows for i, j, _, _, strict in (row,)]
    potential = [F(0)] * size
    for _ in range(size - 1):
        previous = potential
        potential = potential.copy()
        for i, j, limit in edges:
            potential[j] = min(potential[j], previous[i] + limit)
    assert all(potential[j] <= potential[i] + limit for i, j, limit in edges)
    return tuple(x - potential[0] for x in potential)


def check_projected_type():
    # The second coordinate changes its sign relative to a larger affine test.
    g, f = (F(1), F(100)), (F(1), F(25))
    cap, size, grid, q = 8, 3, 2, 1
    budget = cap * size
    assert sign(g[1] - 31) != sign(f[1] - 31)
    same_type_tests = 0
    for a, b, c in product(range(-budget, budget+1), repeat=3):
        if abs(a) + abs(b) + abs(c) <= budget:
            assert sign(a*g[0] + b*g[1] + c) == sign(a*f[0] + b*f[1] + c)
            same_type_tests += 1

    # Each row requires x_j - x_i <= (a*y_0+b*y_1+c)/grid.
    rows = ((0, 1, (0, 1), -1, True), (1, 0, (0, -1), 2, False),
            (1, 2, (1, 0), 0, True), (2, 1, (-1, 0), 1, False),
            (0, 2, (0, 1), -1, False), (2, 0, (0, -1), 1, False))
    assert all(sum(map(abs, coeffs)) + abs(c) <= cap for _, _, coeffs, c, _ in rows)
    original = (F(0), F(197, 4), F(99, 2))
    outgoing = [[] for _ in range(size)]
    for row in rows:
        outgoing[row[0]].append((row[1], row))
    cycle_tests = strict_cycles = 0
    for cycle in simple_cycles(outgoing):
        raw, proxy = (sum(weight(row, v, grid) for row in cycle) for v in (g, f))
        assert sign(raw) == sign(proxy) and raw >= 0
        if any(row[-1] for row in cycle):
            assert proxy > 0
            strict_cycles += 1
        cycle_tests += 1
    transferred = add_shortest_paths(size, rows, f, grid, q)
    for values, point in ((g, original), (f, transferred)):
        for row in rows:
            i, j, _, _, strict = row
            limit = weight(row, values, grid)
            assert point[j] - point[i] < limit if strict else point[j] - point[i] <= limit
    assert all((2*size*q*grid*x).denominator == 1 for x in transferred)
    return {'bounded_type_tests': same_type_tests, 'projected_cycles': cycle_tests,
            'strict_projected_cycles': strict_cycles,
            'transferred_potential': [str(x) for x in transferred]}


class StableSeparation:
    """Give every discovered scale an unused position without moving any old one."""

    def __init__(self, *, q, residual_bound, gap, limit, anchor_slots=False):
        self.q, self.residual_bound, self.gap, self.limit = q, residual_bound, gap, limit
        self.anchor_slots = anchor_slots
        self.anchor = None
        self.slots = ()

    def certificate(self, value):
        scales = tuple(scale for _, scale in self.slots)
        return greedy_digits(value, scales, self.limit)

    def decode(self, value):
        digits, remaining = self.certificate(value)
        if digits is None:
            return None
        residual = bounded_log_floor(remaining, self.q, self.residual_bound)
        if residual is None:
            return None
        return F(residual, self.q) + (self.residual_bound + 1) * sum(
            digit * self.gap ** position
            for (position, _), digit in zip(self.slots, digits, strict=True))

    def anchored_position(self, magnitude):
        if self.anchor is None:
            return self.limit + 1

        def at_least(exponent):
            power = self.gap ** abs(exponent)
            if exponent >= 0:
                return compare_guarded_power(self.anchor, power, magnitude) <= 0
            return compare_guarded_power(magnitude, power, self.anchor) >= 0

        left, right = -self.limit, self.limit + 1
        if not at_least(left) or at_least(right):
            return None
        while right-left > 1:
            middle = (left+right) // 2
            if at_least(middle):
                left = middle
            else:
                right = middle
        return self.limit + 1 + left

    def insert(self, value):
        if len(self.slots) == self.limit:
            return None
        magnitude = max(value, 1 / value)
        if not dyadic_power_at_most(self.gap * (self.residual_bound + 1), magnitude):
            return None
        location = next((i for i, (_, scale) in enumerate(self.slots) if magnitude <= scale),
                        len(self.slots))
        lower = self.slots[location-1] if location else (0, None)
        end = 2*self.limit + (2 if self.anchor_slots else 0)
        upper = self.slots[location] if location < len(self.slots) else (end, None)
        if ((lower[1] is not None and lower[1] ** self.gap >= magnitude)
                or (upper[1] is not None and magnitude ** self.gap >= upper[1])):
            return None
        if not self.slots:
            position, where = self.limit, 'initial'
        elif location == 0:
            position, where = upper[0] - 1, 'lower'
        elif location == len(self.slots):
            position, where = lower[0] + 1, 'upper'
        else:
            position, where = (lower[0] + upper[0]) // 2, 'interior'
        if self.anchor_slots:
            position = self.anchored_position(magnitude)
        if position is None or not lower[0] < position < upper[0]:
            return None
        self.slots = (*self.slots[:location], (position, magnitude), *self.slots[location:])
        if self.anchor is None:
            self.anchor = magnitude
        return where

    def learn(self, value):
        assert self.decode(value) is None
        digits, remaining = self.certificate(value)
        where = (self.insert(remaining) if digits is not None and all(abs(d) <= 1 for d in digits)
                 else None)
        if where is not None:
            return ('residual', where)
        where = self.insert(value)
        return ('raw', where) if where is not None else None


def compare_guarded_power(base, exponent, limit):
    """Compare base**exponent with limit, stopping at the first overshoot."""
    value = F(1)
    for bit in bin(exponent)[2:]:
        value = value * value * (base if bit == '1' else 1)
        if value > limit:
            return 1
    return sign(value - limit)


class StableMotherChart(SeparatedMotherChart):
    def __init__(self, rows):
        super().__init__(rows, (0, 1))
        self.short = StableSeparation(q=16, residual_bound=16, gap=16, limit=4)
        self.events = []

    def ask(self, keys, *, learn):
        for key in keys:
            if key in self.decoded:
                continue
            value = abs(self.raw[key])
            result = self.short.decode(value)
            self.counters['mother_decodes'] += 1
            if result is None:
                if not learn:
                    return False
                event = self.short.learn(value)
                if event is None:
                    raise UnsupportedScale
                self.learned.append(key)
                self.events.append((key, *event))
                raise Restart
            self.decoded[key] = result
        return True


def check_stable_charts():
    cases = []
    for polarity, first, following, insertion in ((1, 5200, 320, 'lower'),
                                                  (-1, 320, 5200, 'upper')):
        target = polarity * pow2(-first)
        rows = ((1, 0, 1, 1, target), (0, 1, 1, 1 + pow2(-following), 0))
        chart = StableMotherChart(rows)
        assert not chart.decoded and not chart.learned
        history, attempts, preserved = [], [], 0

        def price_reply(price):
            nonlocal preserved
            while True:
                attempts.append(price)
                snapshot = dict(chart.decoded)
                try:
                    output = chart.reply(price)
                except Restart:
                    for key, proxy in snapshot.items():
                        assert chart.decoded[key] == chart.short.decode(abs(chart.raw[key])) == proxy
                        preserved += 1
                    continue
                check_chart(chart, output, chart.scales)
                label = exact_labels(output[0], output[2], chart.eps)
                history.append((price, label, output, chart.stored_triangle))
                return output, label

        cold, _ = price_reply((0,)*5)
        assert len(chart.events) == 1
        # Move precisely the two observed nonbasic columns of short norm one.
        steer = {j for j in range(chart.n) if j not in cold[2]
                 and max(abs(row[j]) for row in cold[0]) >= 1}
        assert steer == {2, 3}
        price_reply(tuple(-chart.spec.gap_budget-1 if i in steer else 0 for i in range(chart.n)))
        assert len(chart.events) == 2 and chart.events[1][-1] == insertion
        # Use the raw cofactor that the first successful zero quote actually decoded.
        balance = chart.decoded[1, 4] - chart.decoded[0, 1]
        assert balance.denominator == 1
        _, labels = price_reply((0, 0, 0, 0, int(balance)))
        assert labels[-1] == polarity and len(chart.events) == 2

        # The same true circuit and its mother log differences explain all three replies.
        demand_row = ({0: 0, 2: 0, 3: 0, 4: balance} if polarity > 0 else {0: balance, 4: 0})
        visible = 0
        for price, labels, original, stencil in history:
            chart.stored_triangle = stencil
            replay = chart.reply(price)
            assert replay == original and exact_labels(replay[0], replay[2], chart.eps) == labels
            scores = {i: val - polarity * price[i] for i, val in demand_row.items()}
            top = max(scores.values())
            for i, score in scores.items():
                if score == top:
                    assert labels[i] == polarity
                    visible += 1
        a = tuple(-x for x in rows[1][:-1])
        b = tuple(F(x)/target for x in rows[0][:-1])
        if polarity > 0:
            x = F(1)
            assert all(ai*x <= bi for ai, bi in zip(a, b, strict=True))
            certificate = 'feasible_point'
        else:
            y = (1, 0, 0, 0)
            assert min(y) >= 0 and sum(yi*ai for yi, ai in zip(y, a, strict=True)) == 0
            assert sum(yi*bi for yi, bi in zip(y, b, strict=True)) < 0
            certificate = 'farkas_multiplier'
        cases.append({'certificate': certificate, 'real_quote_attempts': len(attempts),
                      'successful_replayed_charts': len(history), 'refused_attempts': 2,
                      'unchanged_old_proxy_checks': preserved, 'true_circuit_maximum_slots': visible,
                      'scale_events': chart.events,
                      'quotes': [(price, labels) for price, labels, _, _ in history]})
    return cases


def check_position_guard():
    separated = StableSeparation(q=16, residual_bound=16, gap=16, limit=4)
    for exponent, where in ((320, 'initial'), (90000, 'upper')):
        assert separated.learn(pow2(-exponent))[-1] == where
    previous = separated.slots
    lower, middle, upper = 320, 5200, 90000
    assert separated.gap * lower < middle and separated.gap * middle < upper
    assert separated.learn(pow2(-middle)) is None and separated.slots == previous
    anchored = StableSeparation(q=16, residual_bound=16, gap=16, limit=4, anchor_slots=True)
    before = {}
    for exponent, where in ((lower, 'initial'), (upper, 'upper'), (middle, 'interior')):
        datum = pow2(-exponent)
        assert anchored.learn(datum)[-1] == where
        assert all(anchored.decode(value) == proxy for value, proxy in before.items())
        before[datum] = anchored.decode(datum)
    assert tuple(position for position, _ in anchored.slots) == (5, 6, 7)
    return {'separated_interior_scale_without_consecutive_slot': middle,
            'anchored_positions_after_interior_insertion': [position for position, _ in anchored.slots]}


def check_shared_minor_row():
    rows = tuple(tuple(map(F, row)) for row in ((1, 0, 0, 2, 3, 0, 0),
                                                (0, 1, 0, 1, 0, 1, 2),
                                                (0, 0, 1, 0, 1, 3, 1)))
    witness, remaining = rows[0], (5, 6)
    support = [i for i, x in enumerate(witness) if x]
    minors = [determinant([[row[j] for j in (*remaining, i)] for row in rows])
              for i in support]
    assert minors[0] != 0 and [x/minors[0] for x in minors] == [witness[i] for i in support]
    checks = 0
    for zeros in ([], [1], [1, 5], [1, 5, 6]):
        active = [i for i in range(len(witness)) if i not in zeros]
        table, _, _, pivots = contraction_chart(rows, zeros, active, [])
        coeffs = [witness[i] for i in pivots if i in active]
        lifted = [dot(coeffs, column) for column in zip(*table)]
        assert lifted == [witness[i] for i in active]
        checks += len(support)
    alternative = (2, 1, 0, -1, 0, 0, 0)
    assert all(dot(row, alternative) == 0 for row in rows)
    assert alternative[0] > 0 and min(alternative[:3] + alternative[4:]) >= 0
    assert alternative[3] * witness[3] < 0
    return {'restricted_spaces': 4, 'shared_cofactor_ratios': checks, 'rejected_deletion': 3}


def check_budget():
    a6 = PARAMETERS[6][0].exponent
    quota, slack = F('29.381000001'), F(1, 10**6)
    blocks = ceil(7 * quota / slack)
    ell = quota / blocks
    assert quota > a6 and 7 * ell <= slack
    market = max(F('6.8'), 7 + 6*ell, 2+4+slack, 6+slack, 4+2*ell, 7+4*ell)
    assert market <= 7 + slack
    found = {
        'stable_domain_bits': 2,
        'separated_with_reset_total': str(2 + 2 + quota + 7 + slack),
        'stable_across_learning_total': str(1 + 2 + quota + 7 + slack),
        'general_fallback_peak': '20.25',
        'six_slot_blocks': blocks,
    }
    assert F(found['stable_across_learning_total']) == F('39.381001001')
    return found


def checks():
    return {'graph_star': check_star_cycles(), 'projection': check_projected_type(),
            'actual_old_history': check_stable_charts(), 'position_guard': check_position_guard(),
            'shared_circuit': check_shared_minor_row(),
            'schedules': check_budget()}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
