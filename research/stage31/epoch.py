"""Exact checks of cross-epoch leaf charges and label-only root replay."""

from bisect import bisect_right, insort
from collections import Counter
from copy import deepcopy
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import isqrt, prod
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage16.check_basis import box_maxima
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import median, menu_gain, weighted_leaf
from research.stage25.calibration import Restart, determinant
from research.stage26.basis import check_chart, pow2
from research.stage28.epoch import SeparatedMotherChart
from research.stage29.rates import six_slot
from research.stage30.epoch import MarketFrame
from research.stage30.rates import schedule_parameters
from research.stage31.rates import schedule


class Cuts:
    """Shared scalar dictionary with half-open integer leaves."""

    def __init__(self, low, high):
        self.points = [low, high]

    def insert(self, cut):
        if self.points[0] < cut < self.points[-1] and cut not in self.points:
            insort(self.points, cut)

    def length_at(self, value):
        assert self.points[0] <= value < self.points[-1]
        end = bisect_right(self.points, value)
        return self.points[end] - self.points[end - 1]


def directional_values(demands):
    values = {(i,): a for i, a in enumerate(demands)}
    values.update({(i, j): a - b for i, a in enumerate(demands)
                   for j, b in enumerate(demands)})
    return values


def leaf_product(cuts, demands):
    # Multiply with exponents s^2 times the uniform one- and two-slot masses.
    size = len(demands)
    return prod(cuts.length_at(value)**(size if len(key) == 1 else 1)
                for key, value in directional_values(demands).items())


def check_drift():
    rng = Random(3101)
    counts = Counter()
    for size in range(2, 8):
        for _ in range(18):
            cuts = Cuts(-32, 33)
            values = tuple(rng.randrange(1, 16) for _ in range(size))
            start = leaf_product(cuts, values)
            charged = signed_drift = up_drift = F(1)
            for _ in range(5):
                before = leaf_product(cuts, values)
                for _ in range(rng.randrange(1, 8)):
                    cuts.insert(rng.randrange(-32, 33))
                ending = leaf_product(cuts, values)
                charged *= F(before, ending)

                slot = rng.randrange(size)
                new_values = tuple(rng.randrange(1, 16) if i == slot else v
                                   for i, v in enumerate(values))
                next_directions = directional_values(new_values)
                ratios = {key: F(cuts.length_at(next_directions[key]), cuts.length_at(old))
                          for key, old in directional_values(values).items()}
                assert all(ratio == 1 for key, ratio in ratios.items() if slot not in key)
                # For one changed coordinate, the scaled marginal mass is at most 3s.
                assert sum(size if len(key) == 1 else 1
                           for key, ratio in ratios.items() if ratio != 1) <= 3 * size
                step = prod(ratio**(size if len(key) == 1 else 1)
                            for key, ratio in ratios.items())
                step_up = prod(max(F(1), ratio)**(size if len(key) == 1 else 1)
                               for key, ratio in ratios.items())
                assert step == F(leaf_product(cuts, new_values), ending)
                assert step_up <= 65**(3 * size)
                signed_drift *= step
                up_drift *= step_up
                counts['free_shorter_leaf_transitions'] += sum(ratio < 1 for ratio in ratios.values())
                counts['increasing_leaf_transitions'] += sum(ratio > 1 for ratio in ratios.values())
                values = new_values
                counts['epoch_transitions'] += 1
            assert charged == F(start, leaf_product(cuts, values)) * signed_drift
            assert charged <= start * up_drift

    # A shared dictionary can still incur b bits once in each disjoint large leaf.
    periods, bits = 12, 24
    width = 1 << bits
    cuts = Cuts(0, periods * width)
    for epoch in range(1, periods):
        cuts.insert(epoch * width)
    for epoch in range(periods):
        value = epoch * width
        assert cuts.length_at(value) == width
        for j in range(bits - 1, -1, -1):
            cuts.insert(value + (1 << j))
        assert cuts.length_at(value) == 1
    counts['abstract_repeated_bits'] = periods * bits
    return dict(counts)


def choices(y, x, label, band=2):
    movement = (x > y) - (x < y)
    allowed = {movement} if movement else set()
    if abs(x - y) <= band:
        allowed.add(label)
    return allowed


def labels_of(chart, short):
    check_chart(chart, short, chart.scales)
    lower = -2 * chart.n * chart.error
    theta = F(1, 16 * (1 + isqrt(chart.n - 1)))
    assert theta**2 / 16 > -7 * chart.n * lower
    upper = [box_maxima(block, lower, F(2)) for block in short[:2]]
    assert all(min(a, b) < theta for a, b in zip(*upper, strict=True))
    return tuple(1 if a >= theta else -1 for a in upper[0])


def bracket_median(allowed, wanted):
    assert len(allowed) % 2 == 1
    ordered_low, ordered_high = (sorted(bounds[i] for bounds in allowed) for i in range(2))
    middle = len(allowed) // 2
    return ordered_low[middle] <= wanted <= ordered_high[middle]


def check_return_rules():
    checked = Counter()
    for h, score, movement in product((-1, 1), product(range(-3, 2), repeat=2),
                                      product(range(-3, 4), repeat=2)):
        parent_score = tuple(a + h * step for a, step in zip(score, movement, strict=True))
        maximum = max(score)
        label_options = [(h,) if a >= maximum - 2 else (-1, 1) for a in score]
        for z in product(*label_options):
            for step in product((1, 2), repeat=2):
                corrected = [a - h * label * w for a, label, w in zip(score, z, step, strict=True)]
                assert max(corrected) <= maximum - 1
                checked['allowed_corrections'] += 1
            for i, (m, label) in enumerate(zip(movement, z, strict=True)):
                if parent_score[i] >= maximum:
                    assert choices(0, m, label) == {h}
                    checked['payment_implications'] += 1

    for bounds in product(((0, 1), (1, 2), (2, 3), (0, 0)), repeat=3):
        possible = {sorted(v)[1] for v in product(*(range(a, b + 1) for a, b in bounds))}
        for target in range(-1, 5):
            assert bracket_median(bounds, target) == (target in possible)
            checked['median_brackets'] += 1
    # The interface only promises the two-unit band. A third step may undo progress.
    assert max(0 - 3, -3 + 3) == 0
    assert choices(0, 3, -1, band=3) == {-1, 1}
    return dict(checked)


def witness_demands(chart, anchor, reference_slot, support, shift):
    keys = {i: tuple(sorted((*anchor, i))) for i in support}
    assert chart.ask(keys.values(), learn=False)
    base = chart.decoded[keys[reference_slot]]
    return tuple(shift + ((chart.decoded[keys[i]] - base) // 1) for i in support)


def replay_quotes(chart, records):
    copy = deepcopy(chart)
    output = {}
    for price, stanza in dict.fromkeys(records):
        copy.stored_triangle = [dict(row) for row in stanza[0]], stanza[1]
        keys = dict.fromkeys([copy.reference_key, *(key for row in stanza[0] for _, (key, _) in row)])
        assert copy.ask(keys, learn=False)
        reply = copy.reply(price)
        output[price, stanza] = (reply, labels_of(copy, reply))
    assert copy.learned == chart.learned
    return output


def archived_stanza(chart):
    rows, pivots = chart.stored_triangle
    return tuple(tuple(row.items()) for row in rows), pivots


def check_cycle_replay():
    a, e = pow2(-10400), pow2(-640)
    rows = ((1, 0, a, 1, 1, 1), (0, 1, 1, 1, 1, 1 + e))
    frame = MarketFrame(rows)
    chart = frame.chart
    chart.short.base_residual = 32
    assert not frame.attempts and not chart.learned
    first, _ = frame.reply(frame.zero)
    history = [(frame.zero, archived_stanza(chart), first, labels_of(chart, first))]
    old = int(chart.decoded[1, 2])
    balance = (0, 0, old, 0, 0, 0)
    second, _ = frame.reply(balance)
    history.append((balance, archived_stanza(chart), second, labels_of(chart, second)))
    steer = {i for i in (4, 5) if i not in first[2] and max(abs(row[i]) for row in first[0]) >= 1}
    assert steer == {4, 5}
    current = tuple(-chart.spec.gap_budget - 1 if i in steer else 0 for i in range(chart.n))
    frame.reply(current)
    assert frame.transport_events[-1] == ((4, 5), False, None)
    replayed = replay_quotes(chart, [(price, stanza) for price, stanza, _, _ in history])
    assert all(replayed[price, stanza] == (short, labels) for price, stanza, short, labels in history)
    assert chart.decoded[1, 2] - old == -7920
    assert check_original_lp(rows, 0, point=(0,)) == 'primal_point'
    return {'completed_quotes_preserved': len(history), 'failed_uniform_bin_transport': True,
            'real_attempts': len(frame.attempts), 'learned': chart.learned,
            'original_feasible_point': 0}


def check_dense_drift():
    a, e = pow2(-10400), pow2(-640)
    rows = ((1, 0, a, a**2, a**3, a**4, a, a), (0, 1, 1, 1, 1, 1, 1, 1 + e))
    chart = SeparatedMotherChart(rows, (0, 1))
    chart.short.base_residual = 32
    zero = (0,) * chart.n
    try:
        chart.reply(zero)
    except Restart:
        assert chart.learned == [(1, 2)]
    else:
        raise AssertionError('empty chart should reject the first scale')
    first = chart.reply(zero)
    first_labels = labels_of(chart, first)
    support = (0, 2, 3, 4, 5, 6, 7)
    offset = 1 << 16
    before = witness_demands(chart, (1,), 0, support, offset)
    assert all(rows[0][i] > 0 for i in support) and rows[0][1] == 0
    steer = tuple(int(chart.decoded[1, i]) - chart.spec.gap_budget - 1 if i in (6, 7) else 0
                  for i in range(chart.n))
    try:
        chart.reply(steer)
    except Restart:
        assert chart.learned == [(1, 2), (6, 7)]
    else:
        raise AssertionError('steering should expose the cancellation minor')
    after = witness_demands(chart, (1,), 0, support, offset)
    short = chart.reply(steer)
    second_labels = labels_of(chart, short)
    assert before[0] == after[0] and all(x != y for x, y in zip(before[1:], after[1:], strict=True))
    assert min(after) >= 1
    for demand, price, labels in ((before, zero, first_labels), (after, steer, second_labels)):
        scores = {i: a - price[i] for i, a in zip(support, demand, strict=True)}
        assert all(labels[i] == 1 for i, value in scores.items() if value >= max(scores.values()) - 2)
    assert check_original_lp(rows, 0, point=(0,)) == 'primal_point'
    return {'learned': chart.learned, 'support': len(support), 'moved_coordinates': len(support) - 1,
            'absolute_price_frame': True, 'old_relative_demands': tuple(x - offset for x in before),
            'new_relative_demands': tuple(x - offset for x in after), 'original_feasible_point': 0}


def cycle_rows(rank, epsilon, side):
    rows = []
    for i in range(rank):
        tail = [F(0)] * rank
        tail[i] = 1 + epsilon if side > 0 and i == 0 else 1
        tail[(i + 1) % rank] = -1 - epsilon if side < 0 and i == rank - 1 else -1
        rows.append(tuple(int(i == j) for j in range(rank)) + tuple(tail))
    return tuple(rows)


def check_original_lp(rows, target, point=None, y=None):
    slots = tuple(i for i in range(len(rows[0])) if i != target)
    assert rows[0][target] == 1 and all(row[target] == 0 for row in rows[1:])
    A = [tuple(-row[i] for row in rows[1:]) for i in slots]
    b = [rows[0][i] for i in slots]
    if point is not None:
        assert all(sum(a*x for a, x in zip(row, point, strict=True)) <= upper
                   for row, upper in zip(A, b, strict=True))
        return 'primal_point'
    assert y is not None and y[target] == 0 and min(y) >= 0
    assert all(sum(y[i]*a for i, a in zip(slots, column, strict=True)) == 0 for column in zip(*A))
    assert sum(y[i]*upper for i, upper in zip(slots, b, strict=True)) < 0
    return 'farkas_multiplier'


def check_offline_learning():
    epsilon = pow2(-4600)
    certificates = []
    for rank, side in product((2, 3, 5), (1, -1)):
        rows = cycle_rows(rank, epsilon, side)
        heads = tuple(range(rank))
        tails = tuple(range(rank, 2 * rank))
        chart = SeparatedMotherChart(rows, heads)
        chart.short.base_residual = 180
        shallow = set(combinations(range(2 * rank), rank)) - {tails}
        nonzero = tuple(key for key in sorted(shallow) if chart.minor(key))
        assert set(abs(chart.raw[key]) for key in nonzero) <= {1, 1 + epsilon}
        assert determinant([[row[j] for j in tails] for row in rows]) == side * epsilon
        assert chart.ask(nonzero, learn=False) and not chart.learned and not any(chart.decoded.values())
        zero = (0,) * chart.n
        original = chart.reply(zero)
        check_chart(chart, original, chart.scales)
        assert original[2] == heads and not chart.learned and tails not in chart.raw
        probe = (0,) * rank + (-chart.spec.gap_budget - 1,) * rank
        try:
            chart.reply(probe)
        except Restart:
            assert chart.learned == [tails]
        else:
            raise AssertionError('the full-exchange minor should still need learning')
        short = chart.reply(probe)
        check_chart(chart, short, chart.scales)
        assert chart.learned == [tails]
        y = (0,) * rank + (1,) + (1 + epsilon,) * (rank - 1)
        result = check_original_lp(rows, 0, point=(1,) * (rank - 1) if side == 1 else None, y=y)
        certificates.append({'rank': rank, 'nonzero_proper_exchanges': len(nonzero),
                             'learned': tails, 'certificate': result, 'quote_attempts': 3})
    return certificates


@dataclass(frozen=True)
class Probe:
    proposed: tuple
    returned: tuple
    price_key: tuple
    feedback: tuple


@dataclass(frozen=True)
class VoteNode:
    result: tuple
    probes: tuple


def check_vote_nodes(nodes, replayed):
    visits = 0
    for node in nodes:
        allowed = []
        for probe in node.probes:
            labels = replayed[probe.price_key][1][:len(node.result)]
            assert all(v in choices(y, x, z) for v, y, x, z in
                       zip(probe.feedback, probe.proposed, probe.returned, labels, strict=True))
            allowed.append(tuple(tuple(sorted((x + z, x + 2*z))) for x, z in
                                 zip(probe.returned, labels, strict=True)))
            visits += 1
        assert all(bracket_median(bounds, target) for bounds, target in
                   zip(zip(*allowed), node.result, strict=True))
    return visits


def check_changed_labels():
    a, e = pow2(-5200), pow2(-320)
    rows = ((1, 0, 1, 1, a), (0, 1, 1, 1 + e, 0))
    chart = SeparatedMotherChart(rows, (0, 1))
    zero = (0,) * chart.n
    try:
        chart.reply(zero)
    except Restart:
        assert chart.learned == [(1, 4)]
    else:
        raise AssertionError('expected a first restriction on the scale of the final slot')
    first = chart.reply(zero)
    check_chart(chart, first, chart.scales)
    balance = int(chart.decoded[1, 4])

    anchors = {(h, i): ((i, h),) for h, i in product((-1, 1), range(chart.n))}
    funds = dict.fromkeys(anchors, F(1))
    probes, old_labels, corrections = [], [], []
    for offset in (-10, 10, 30):
        y, _ = circulation_price([(h, funds[h, i], menu) for (h, i), menu in anchors.items()], chart.n)
        assert y == (1,) * chart.n
        x = (0, 0, 0, 0, balance + offset)
        short = chart.reply(x)
        z = labels_of(chart, short)
        v = (-1,) * chart.n
        assert all(a in choices(b, c, d) for a, b, c, d in zip(v, y, x, z, strict=True))
        gains = {key: menu_gain(key[0], menu, y, v) for key, menu in anchors.items()}
        assert sum(funds[key] * gain for key, gain in gains.items()) < 0
        funds = {key: amount * (1 + F(1, 8)*gains[key]) for key, amount in funds.items()}
        probes.append(Probe(y, x, (x, archived_stanza(chart)), v))
        old_labels.append(z)
        corrections.append(tuple(p + label for p, label in zip(x, z, strict=True)))

    steer = (0, 0, -chart.spec.gap_budget - 1, -chart.spec.gap_budget - 1, 0)
    try:
        chart.reply(steer)
    except Restart:
        assert chart.learned == [(1, 4), (2, 3)]
    else:
        raise AssertionError('expected the additional cancellation scale')
    check_chart(chart, chart.reply(steer), chart.scales)
    replayed = replay_quotes(chart, [probe.price_key for probe in probes])
    changed = sum(u != v for probe, old in zip(probes, old_labels, strict=True)
                  for u, v in zip(old, replayed[probe.price_key][1], strict=True))
    assert changed == 2
    result = median(corrections)
    assert check_vote_nodes((VoteNode(result, tuple(probes)),), replayed) == 3
    assert check_original_lp(rows, 0, point=(0,)) == 'primal_point'
    return {'changed_scalar_labels': changed, 'replayed_probe_records': len(probes),
            'unchanged_parent_return': result, 'actual_learning_indices': chart.learned}


def check_funded_votes(side):
    filler = cycle_rows(2, pow2(-4600), 1)
    rows = ((1, side, 0, 0, 0, 0), *((0, 0, *row) for row in filler))
    chart = SeparatedMotherChart(rows, (0, 2, 3))
    chart.short.base_residual = 180
    tree = schedule_parameters()[0]
    c, eta = tree.investment(0), tree.eta
    counts = Counter()
    funds = dict.fromkeys(product((-1, 1), product(product(range(2), (1, 2)), repeat=2)), F(1))
    fanout = (3, 3, 1)
    records, nodes = [], []
    cuts = Cuts(-32, 33)

    def visit(balance, path):
        level = len(path)
        if level == len(fanout):
            return weighted_leaf(path, (F(4),) * len(path)), balance
        probes, candidates = [], []
        for _ in range(fanout[level]):
            menus = {(h, guesses): tuple((i, b - level - 1) for i, b in guesses)
                     for h, guesses in balance}
            price, _ = circulation_price([(key[0], w, menus[key]) for key, w in balance.items()], 2)
            cuts.insert(price[0] - price[1])
            cuts.insert(price[0] - price[1] + 1)
            for component in price:
                cuts.insert(component + level + 1)
                cuts.insert(component + level + 2)
            child, returns = visit({key: c * w for key, w in balance.items()}, (*path, price))
            assert sum(returns.values()) <= c * sum(balance.values())
            full_price = (*child, 0, 0, 0, 0)
            short = chart.reply(full_price)
            key = full_price, archived_stanza(chart)
            records.append(key)
            z = labels_of(chart, short)[:2]
            assert z == (side, side)
            direction = tuple(label if label in choices(y, x, label) else
                              ((x > y) - (x < y)) for y, x, label in zip(price, child, z, strict=True))
            gains = {key: menu_gain(key[0], menu, price, direction) for key, menu in menus.items()}
            assert sum(balance[key] * gain for key, gain in gains.items()) <= 0
            updated = {key: (1 - c) * w * (1 + eta * gains[key]) + returns[key]
                       for key, w in balance.items()}
            assert all(w > 0 for w in updated.values()) and sum(updated.values()) <= sum(balance.values())
            balance = updated
            corrected = tuple(x + k * label for x, k, label in zip(child, (1, 2), z, strict=True))
            assert max(1 - side * v for v in corrected) <= max(1 - side * v for v in child) - 1
            probes.append(Probe(price, child, key, direction))
            candidates.append(corrected)
            counts['cash_updates'] += len(balance)
        result = median(candidates)
        nodes.append(VoteNode(result, tuple(probes)))
        return result, balance

    assert not chart.learned and not chart.decoded and not records and cuts.points == [-32, 33]
    before, _ = visit(funds, ())
    assert side * before[0] > 0 and not chart.learned
    first_nodes, first_records = tuple(nodes), tuple(records)
    probe = (0, 0, 0, 0, -chart.spec.gap_budget - 1, -chart.spec.gap_budget - 1)
    try:
        chart.reply(probe)
    except Restart:
        assert chart.learned == [(0, 4, 5)]
    else:
        raise AssertionError('the observed tail pair should expose a new minor')
    check_chart(chart, chart.reply(probe), chart.scales)
    replayed = replay_quotes(chart, first_records)
    counts['restored_old_probe_records'] = check_vote_nodes(first_nodes, replayed)
    assert counts['restored_old_probe_records'] == len(first_records)
    after, _ = visit(funds, ())
    assert side * after[0] > 0 and chart.learned == [(0, 4, 5)]
    result = check_original_lp(rows, 0, point=(0, 0) if side > 0 else None, y=(0, 1, 0, 0, 0, 0))
    return {'side': side, 'completed_root_votes': [before[0], after[0]], 'actual_market_quotes': len(records),
            'active_calibration_attempts': 2, 'distinct_old_replays': len(replayed),
            'learned': chart.learned, 'original_certificate': result, **counts}


def checks():
    rate = schedule_parameters()[0].exponent
    models = ('mixed', 'market_bits')
    old_cost = {model: six_slot(model, rate, periods=1)['total'] for model in models}
    cost = {model: schedule(model, revoked_power=5)['total'] for model in models}
    assert old_cost == {'mixed': '42.274725275', 'market_bits': '42.274726275'}
    assert cost == {'mixed': '41.174888893', 'market_bits': '41.227919627'}
    return {'drift': check_drift(), 'return_rules': check_return_rules(), 'cycle_replay': check_cycle_replay(),
            'dense_drift': check_dense_drift(), 'offline_obstruction': check_offline_learning(),
            'changed_labels': check_changed_labels(),
            'funded_votes': [check_funded_votes(side) for side in (1, -1)],
            'conditional_exponents': cost, 'stage30_conditional_exponents': old_cost}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
