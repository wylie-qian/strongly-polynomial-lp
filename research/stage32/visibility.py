"""Exact checks for calibrated gap bounds and a pivot-free path certificate."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
import json
from math import isqrt, prod
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage16.check_basis import box_maxima
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import median, menu_gain, weighted_leaf
from research.stage25.calibration import dyadic_log
from research.stage27.decoder import ModularMotherChart, Restart, pow2
from research.stage27.rates import FLOW_SLACK, UNIT, decimal9
from research.stage28.cash import original_certificate
from research.stage28.tree import FEE, lower_log, upper_log
from research.stage30.pay import PARAMETERS
from research.stage31.rates import strict_quota


SIDES = (-1, 1)
COVERED = Q(17, 35)
RATES = {5: Q('29.89'), 6: Q('28.15')}
FANOUTS = {5: 6549, 6: 16473}


def precision(n):
    return (4_000_000 * n**3 - 1).bit_length()


def uniform_band(n, scale):
    outer = 128 * (1 + isqrt(n - 1))
    return scale * (outer.bit_length() - 1)


def certified_gap(width, error, scale):
    upper = 4 * (width + error)
    if upper > 1:
        return 0
    shift = upper.denominator.bit_length() - upper.numerator.bit_length()
    if upper * 2**shift > 1:
        shift -= 1
    assert 0 <= shift and upper * 2**shift <= 1 < upper * 2**(shift + 1)
    return scale * shift + 1


@dataclass(frozen=True)
class Visibility:
    widths: dict
    gaps: dict
    labels: tuple


def chart_visibility(chart, price, scale):
    """The tiny reference LP enumerates vertices, just as in stage 16."""
    p = tuple(Q(q, scale) for q in price)
    positive, negative, *_ = chart.reply(p)
    error = chart.n * chart.error
    assert chart.error == pow2(-precision(chart.n))
    widths = {
        h: tuple(box_maxima(rows, -error, Q(2))) if rows else (Q(0),) * chart.n
        for h, rows in ((1, positive), (-1, negative))
    }
    labels = tuple(1 if a >= b else -1
                   for a, b in zip(widths[1], widths[-1], strict=True))
    gaps = {h: tuple(certified_gap(w, error, scale) for w in widths[h]) for h in SIDES}
    for i, label in enumerate(labels):
        assert widths[1][i] * widths[-1][i] <= 2 * (chart.n - 1) * error
        assert gaps[-label][i] >= uniform_band(chart.n, scale) + 1
    return Visibility(widths, gaps, labels), (positive, negative)


def feedback(proposal, returned, visible):
    margins = {h: tuple(gap - h*(x-y) for gap, x, y in
                        zip(visible.gaps[h], returned, proposal, strict=True)) for h in SIDES}
    direction = tuple(1 if pos < neg else -1 if neg < pos else label
                      for pos, neg, label in zip(margins[1], margins[-1], visible.labels,
                                                 strict=True))
    margin = {h: min((g for g, v in zip(margins[h], direction, strict=True) if v != h),
                     default=None) for h in SIDES}
    assert all(value is None or value >= 1 for value in margin.values())
    return direction, margin


@dataclass(frozen=True)
class Edge:
    proposal: tuple
    returned: tuple
    margin: dict
    boost: Q
    normalizer: Q
    jump: int


def leaf_guard(path, leaf, visible):
    """Verify the product condition with no demands or circuit support."""
    n = len(leaf)
    limit = n * prod(edge.normalizer for edge in path)
    remaining = sum(edge.jump for edge in path)
    credit = [Q(1)] * n
    for edge in path:
        remaining -= edge.jump
        upper = {h: max(h*(p-x)-gap for p, x, gap in
                        zip(leaf, edge.returned, visible.gaps[h], strict=True)) for h in SIDES}
        for i, h in enumerate(visible.labels):
            move = h * (edge.proposal[i] - leaf[i])
            margin = edge.margin[h]
            if move <= remaining and (margin is None or upper[h] + move < margin):
                credit[i] *= edge.boost
    return all(value > limit for value in credit), tuple(credit), limit


def rate_certificate(k):
    p = PARAMETERS[k]
    r, a = FANOUTS[k], RATES[k]
    hit = 1 - (1 - p.delta)**k
    gain, loss = lower_log(1+p.eta), lower_log(1-p.eta)
    epsilon = hit * gain + (1-hit) * loss
    slope = epsilon/2 + lower_log(1-p.stake) - FEE
    entry = p.stake / ((1-p.stake) * (1+p.eta))
    transfer = (p.boost / p.normalizer)**k
    margin = r*slope + lower_log(entry) - transfer*(epsilon-loss)
    geometric = COVERED*lower_log(p.boost) - upper_log(p.normalizer)
    rate_margin = a * geometric - upper_log(r)
    assert r % 2 == 1 and min(epsilon, slope, margin, geometric, rate_margin) > 0
    return {'fanout': r, 'rate_bound': str(a), 'cash_margin': float(margin),
            'log_rate_margin': float(rate_margin)}


def schedule():
    six = strict_quota(RATES[6])
    head = strict_quota(RATES[6] * (1 - 1/RATES[5]))
    assert six / RATES[6] > 1 and head / RATES[6] + 1/RATES[5] > 1
    mixed = 6 + six + 7 + FLOW_SLACK
    bits = 6 + head + 8 + FLOW_SLACK
    assert Q('42.174888893')-mixed > 1 and Q('42.227919627')-bits > 1
    return {'mixed': decimal9(mixed), 'market_bits': decimal9(bits),
            'head_quota': decimal9(head), 'tail_quota': '1',
            'rebuild_peak': '20.25', 'quota_grid': f'1/{UNIT}'}


def rank_one_circuits(row):
    if all(value > 0 for value in row):
        yield 1, tuple(enumerate(row))
    for i, value in enumerate(row):
        for j in range(i+1, len(row)):
            if value*row[j] < 0:
                yield -1, ((i, abs(row[j])), (j, abs(value)))


def check_charts():
    rng = Random(3201)
    counts = Counter()
    for row in ((1, 1), (1, -1), (1, Q(1, 2), 2), (1, -Q(1, 2), -2)):
        chart = ModularMotherChart((row,), (0,))
        for scale in (1, 4, 16):
            for round_index in range(30):
                # Noninteger physical prices and both clipped and visible slots.
                radius = 80 if round_index % 2 else 3
                price = tuple(rng.randrange(-radius*scale, radius*scale+1) for _ in row)
                visible, _ = chart_visibility(chart, price, scale)
                counts['real_chart_quotes'] += 1
                counts['fractional_quotes'] += any(x % scale for x in price)
                assert not chart.learned
                for h, circuit in rank_one_circuits(row):
                    scores = {i: scale*dyadic_log(coef)-h*price[i] for i, coef in circuit}
                    maximum = max(scores.values())
                    for i, value in scores.items():
                        width = visible.widths[h][i]
                        error = chart.n * chart.error
                        assert pow2(value-maximum) <= (width+error)**scale
                        assert maximum-value >= visible.gaps[h][i]
                        if value >= maximum-uniform_band(chart.n, scale):
                            assert visible.labels[i] == h
                            counts['near_max_labels'] += 1
                        counts['ratios_and_gap_bounds'] += 1
    assert counts['fractional_quotes'] and counts['near_max_labels']
    return dict(counts)


def check_coarsening():
    chart = ModularMotherChart(((Q(1), Q(1 << (precision(2)+10))),), (0,))
    try:
        chart_visibility(chart, (0, 0), 1)
    except Restart:
        pass
    visible, _ = chart_visibility(chart, (0, 0), 1)
    row = chart.cofactor_row((), 1)
    logs = chart.scores(row, (0, 0))
    assert logs == {0: Q(0), 1: Q(precision(2)+10)}
    physical_unit = int(logs[1]) + 1
    coarse = [value//physical_unit for value in logs.values()]
    assert coarse == [0, 0] and visible.labels == (-1, 1)
    return {'physical_unit': physical_unit, 'coarse_tied_demands': coarse,
            'true_positive_slot_with_negative_label': 0}


def check_physical_band_limit():
    n = 4
    bits = (precision(n)+7)//2
    delta = pow2(-bits)
    first = (Q(1), Q(0), -delta, delta)
    matrices = ((first, (Q(0), Q(1), delta**2, Q(0))),
                (first, (Q(0), Q(1), delta**2, -2*delta**2)))
    replies = []
    counts = Counter()
    for rows in matrices:
        chart = ModularMotherChart(rows, (0, 1))
        for _ in range(8):
            try:
                visible, graphs = chart_visibility(chart, (0,)*n, 1)
                break
            except Restart:
                counts['learning_restarts'] += 1
        else:
            raise AssertionError('small instance failed to finish learning')
        for key, proxy in chart.decoded.items():
            raw = abs(Q(chart.raw[key]))
            exponent = raw.numerator.bit_length()-raw.denominator.bit_length()
            assert proxy == exponent and raw == pow2(exponent)
        replies.append((visible, graphs))
    assert replies[0] == replies[1]
    assert replies[0][1][0] == [first, (Q(0), Q(1), Q(0), Q(0))]

    plus = tuple(delta*a+b for a, b in zip(*matrices[0], strict=True))
    minus = (delta, Q(0), Q(2), Q(1))
    assert plus == (delta, Q(1), Q(0), delta**2)
    assert all(sum(a*b for a, b in zip(row, minus, strict=True)) == 0 for row in matrices[1])
    assert max(plus)/plus[0] == pow2(bits)
    assert max(minus)/minus[0] == pow2(bits+1)
    return {'precision': precision(n), 'positive_gap': bits, 'negative_gap': bits+1,
            'same_label': replies[0][0].labels[0], **counts}


def check_local_payments():
    rng = Random(3202)
    counts = Counter()
    for turn in range(3000):
        h = SIDES[turn % 2]
        level, jump = rng.randrange(5), rng.randrange(1, 4)
        x = tuple(rng.randrange(-15, 16) for _ in range(3))
        y = tuple(rng.randrange(-15, 16) for _ in range(3))
        demand = tuple(rng.randrange(1, 12) for _ in range(3))
        dx = tuple(a-h*p for a, p in zip(demand, x, strict=True))
        dy = tuple(a-h*p for a, p in zip(demand, y, strict=True))
        maximum = max(dx)
        gaps = {h: tuple(rng.randrange(maximum-d+1) for d in dx)}
        gaps[-h] = tuple(rng.randrange(int(not g), 20) for g in gaps[h])
        z = tuple(h if a <= b else -h for a, b in zip(gaps[h], gaps[-h], strict=True))
        direction, margin = feedback(y, x, Visibility({}, gaps, z))
        assert all(margin[h] is not None and d <= maximum-margin[h]
                   for d, v in zip(dy, direction, strict=True) if v != h)
        offset = jump*(level+1)
        cutoff = max(offset+1, maximum-margin[h]+1) if margin[h] is not None else offset+1
        strong = {i for i, d in enumerate(dy) if d >= cutoff}
        for slots in product(range(3), repeat=2):
            bids = tuple((i, demand[i]-offset) for i in slots)
            gain = menu_gain(h, bids, y, direction)
            if maximum <= offset:
                assert gain >= 0
                counts['successful_menu_payments'] += 1
            if strong.intersection(slots):
                assert gain == 1
                counts['strong_menu_payments'] += 1
    return dict(counts)


def check_leaf_paths():
    counts = Counter()
    rng = Random(3203)
    scale = 4
    for side in SIDES:
        chart = ModularMotherChart(((Q(1), Q(side)),), (0,))
        for slots in (5, 6):
            params = PARAMETERS[slots]
            assert (params.boost_root / params.normalizer)**7 > 2
            for _ in range(16):
                proposals = [tuple(rng.randrange(-5, 6) for _ in range(2)) for _ in range(7)]
                path = []
                for y in proposals:
                    x = tuple(rng.randrange(-5, 6) for _ in range(2))
                    visible, _ = chart_visibility(chart, x, scale)
                    _, margin = feedback(y, x, visible)
                    jump = rng.choice((1, 4, 8))
                    assert 2*jump-1 <= uniform_band(chart.n, scale)
                    path.append(Edge(y, x, margin, params.boost, params.normalizer, jump))
                leaf = weighted_leaf(proposals, [p.boost for p in path])
                visible, _ = chart_visibility(chart, leaf, scale)
                passed, _, _ = leaf_guard(path, leaf, visible)
                assert passed
                counts['physically_narrow_paths'] += 1

    # The original path obstruction is also detected with exact stage-26 charts.
    params = PARAMETERS[6]
    chart = ModularMotherChart(((Q(1), Q(1)),), (0,))
    residues = (200, 180, 120, 40, 0)
    child_residues = (960, 970, 180, 170, 120)
    y_prices = [(-a*scale,)*2 for a in residues]
    path = []
    for y, a in zip(y_prices, child_residues, strict=True):
        x = (-a*scale,)*2
        visible, _ = chart_visibility(chart, x, scale)
        _, margin = feedback(y, x, visible)
        path.append(Edge(y, x, margin, params.boost, params.normalizer, scale))
    leaf = weighted_leaf(y_prices, [p.boost for p in path])
    visible, _ = chart_visibility(chart, leaf, scale)
    passed, _, _ = leaf_guard(path, leaf, visible)
    assert not passed
    counts['rejected_descending_path'] += 1
    return dict(counts)


def check_indistinguishable_payments():
    counts = Counter()
    for scale in (1, 4, 16):
        plus = ModularMotherChart(((Q(1), Q(1)),), (0,))
        minus = ModularMotherChart(((Q(1), Q(-1)),), (0,))
        a, jump = 10*scale, scale
        for magnitude in (plus.spec.cutoff+100, 2**16, 2**85):
            large = magnitude*scale
            y, x = (-large, 0), (-2*large, -scale)
            for t, u in product((0, 1, 2, 3, 4), repeat=2):
                p = (x[0]+(y[0]-x[0])*t//4, x[1]+(y[1]-x[1])*u//4)
                first = chart_visibility(plus, p, scale)
                second = chart_visibility(minus, p, scale)
                assert first == second and first[0].labels == (1, -1)
                assert first[1] == ([(Q(1), Q(0))], [(Q(0), Q(1))])
                counts['identical_actual_short_chart_queries'] += 1
            z, _ = chart_visibility(plus, x, scale)
            direction, margin = feedback(y, x, z)
            assert direction == (-1, -1)
            others = ((-4*large, -scale), (-5*large, -scale))
            corrected = []
            for child in (x, *others):
                visible, _ = chart_visibility(plus, child, scale)
                corrected.append(tuple(p+jump*v for p, v in zip(child, visible.labels, strict=True)))
            parent = median(corrected)
            child_plus = max(a-p for p in x)
            assert jump < child_plus < max(a-p for p in parent) + jump
            assert max(a-p for p in y) < child_plus-margin[1]+1
            assert a > jump and a >= max(a+p for p in x)
            win = ((1, a-jump),) * 6
            market = [(h, Q(3), ((i, h*p),)) for i, p in enumerate(y) for h in SIDES]
            market += [(h, Q(1), win) for h in SIDES]
            assert circulation_price(market, 2)[0] == y
            for v in product(SIDES, repeat=2):
                assert sum(w*menu_gain(h, menu, y, v) for h, w, menu in market) <= 0
                assert menu_gain(1, win, y, v) == -menu_gain(-1, win, y, v)
                counts['actual_all_feedback_clearing_checks'] += 1
            assert menu_gain(1, win, y, direction) == -1
            assert menu_gain(-1, win, y, direction) == 1
            counts['opposite_true_menu_gains'] += 1
    return dict(counts)


def check_small_markets():
    """Run both sides through real clearing, child investments and the leaf test."""
    counts, results = Counter(), {}
    params = PARAMETERS[6]
    scale, jumps, fans = 4, (2, 1, 2, 1, 2), (3, 1, 3, 1, 1)
    slots = tuple(product(range(2), (-2, 2, 6)))
    menus = set(tuple(sorted(pair)) for pair in product(slots, repeat=2))
    opening = dict.fromkeys(product(SIDES, sorted(menus)), Q(1))
    for h in SIDES:
        chart = ModularMotherChart(((Q(1), Q(h)),), (0,))

        def visit(path, cash):
            level = len(path)
            if level == len(fans):
                price = weighted_leaf(path, (params.boost,)*level)
                return price, cash, [(price, None, ())]
            offset = sum(jumps[:level+1])
            returned, leaves = [], []
            for _ in range(fans[level]):
                active = {(side, bids): tuple((i, a-offset) for i, a in bids)
                          for side, bids in cash}
                market = [(side, w, active[side, bids]) for (side, bids), w in cash.items()]
                y, _ = circulation_price(market, 2)
                next_cash = {key: w*params.stake for key, w in cash.items()}
                x, refunded, paths = visit((*path, y), next_cash)
                visible, _ = chart_visibility(chart, x, scale)
                direction, margin = feedback(y, x, visible)
                edge = Edge(y, x, margin, params.boost, params.normalizer, jumps[level])
                for leaf, observed, history in paths:
                    leaves.append((leaf, observed or visible, (edge, *history)))
                updated = {}
                for (side, bids), w in cash.items():
                    gain = menu_gain(side, active[side, bids], y, direction)
                    kept = w*(1-params.stake)*(1+params.eta*gain)
                    updated[side, bids] = kept + refunded[side, bids]
                    assert updated[side, bids] > 0
                    counts['actual_account_updates'] += 1
                    counts['nonzero_market_payments'] += gain != 0
                assert sum(updated.values()) <= sum(cash.values())
                cash = updated
                returned.append(tuple(v+jumps[level]*s for v, s in zip(x, visible.labels, strict=True)))
                counts['actual_cleared_probes'] += 1
            return median(returned), cash, leaves

        result, _, paths = visit((), opening)
        for leaf, observed, history in paths:
            assert leaf_guard(history, leaf, observed)[0]
            counts['guarded_actual_leaves'] += 1
        certificate = original_certificate(h, result[0])
        assert certificate == ('feasible' if h > 0 else 'infeasible')
        results[certificate] = result
    return {**counts, 'certified_returns': results}


if __name__ == '__main__':
    result = {'rates': {k: rate_certificate(k) for k in RATES}, 'schedule': schedule(),
              'charts': check_charts(), 'payments': check_local_payments(),
              'paths': check_leaf_paths(), 'coarsening': check_coarsening(),
              'physical_band_limit': check_physical_band_limit(),
              'small_markets': check_small_markets(),
              'indistinguishable': check_indistinguishable_payments()}
    print(json.dumps(result, sort_keys=True))
