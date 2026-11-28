"""Independent checks of finite-difference settlement and real short-chart labels."""

from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from math import ceil, floor, isqrt, lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage16.check_basis import box_maxima
from research.stage21.full_market import median, menu_gain
from research.stage25.charge import FEE
from research.stage25.market import market_energy
from research.stage27.decoder import ModularMotherChart, check_chart, exact_labels, pow2
from research.stage28.cash import original_certificate
from research.stage28.market import Representative, price_certificate


QUARTERS = (Q(1, 4), Q(3, 4))
WEIGHT = Q(1, 5)


def shift(menu, offset):
    return tuple((i, b - offset) for i, b in menu)


def displaced(price, direction, amount=1):
    return tuple(p + amount * v for p, v in zip(price, direction, strict=True))


def utility(side, menu, price):
    scores = (b - side * price[i] for i, b in menu)
    best = max(scores, default=0)
    return WEIGHT * max(0, best) + (1 - WEIGHT) * max(0, best - 1)


def old_bound(side, menu, price, direction):
    return (WEIGHT * menu_gain(side, menu, price, direction)
            + (1 - WEIGHT) * menu_gain(side, shift(menu, 1), price, direction))


def payment(side, menu, price, direction):
    return utility(side, menu, price) - utility(side, menu, displaced(price, direction))


def verified_payment(side, menu, price, direction):
    gain = payment(side, menu, price, direction)
    two_point = sum(old_bound(side, menu, displaced(price, direction, q), direction)
                    for q in QUARTERS) / 2
    assert -1 <= gain == two_point <= old_bound(side, menu, price, direction) <= 1
    return gain


def feedback(proposal, returned, labels):
    return tuple(label if abs(x - y) <= 1 else (1 if x > y else -1)
                 for y, x, label in zip(proposal, returned, labels, strict=True))


def check_local_cases():
    counts = Counter()
    signs, price = (-1, 1), (0, 0)
    amounts = (-3, -1, 0, 1, 3)
    for h, threshold in product(signs, (0, 1)):
        for surplus in product(range(-2, 3), repeat=2):
            for child in product(amounts, repeat=2):
                at_child = tuple(b - h * x for b, x in zip(surplus, child, strict=True))
                maximum = max(at_child)
                allowed = [(h,) if x >= maximum - 2 else signs for x in at_child]
                for labels in product(*allowed):
                    v = feedback(price, child, labels)
                    assert all(v[i] == h for i in range(2) if surplus[i] >= maximum - 1)
                    counts['admissible_feedbacks'] += 1
                    for slots in ((), *product(range(2), repeat=2)):
                        menu = tuple((i, surplus[i] - threshold) for i in slots)
                        best = max((surplus[i] for i in slots), default=threshold)
                        gain = verified_payment(h, menu, price, v)
                        if maximum <= threshold + 1:
                            assert gain == (0 if best <= threshold else
                                            WEIGHT if best == threshold + 1 else 1)
                            counts['weak_cases'] += 1
                        if maximum > threshold + 1 and best >= maximum:
                            assert gain == 1
                            counts['strong_hits'] += 1
                        if best <= threshold:
                            assert gain >= -WEIGHT
                            counts['no_hit_cases'] += 1
                        counts['strict_initial_bounds'] += gain < old_bound(h, menu, price, v)
                        counts['menu_payments'] += 1
    assert all(counts[key] > 0
               for key in ('weak_cases', 'strong_hits', 'no_hit_cases', 'strict_initial_bounds'))
    return dict(counts)


def check_precut_geometry():
    counts = Counter()
    for h, left, right in product((-1, 1), repeat=3):
        dy = left - right
        thresholds = {
            'exit': {h * (left + q * v) + offset
                     for q, v, offset in product(QUARTERS, (-1, 1), (0, 1))},
            'pair': {h * (dy + q * dv) for q, dv in product(QUARTERS, (-2, 0, 2))},
        }
        for kind, tests in thresholds.items():
            cuts = sorted({b for t in tests for b in (ceil(t), floor(t) + 1)})
            assert len(cuts) <= 4
            signatures = {}
            for value in range(-9, 10):
                comparisons = tuple((value > t) - (value < t) for t in sorted(tests))
                bin_id = bisect_right(cuts, value)
                assert signatures.setdefault(bin_id, comparisons) == comparisons
                counts[kind + '_integer_points'] += 1
    return dict(counts)


def soft_labels(chart, price):
    reply = chart.reply(price)
    check_chart(chart, reply, [pow2(-p) for p in price])
    delta = 2 * chart.n * chart.error
    theta = Q(1, 16 * (1 + isqrt(chart.n - 1)))
    assert theta**2 / 16 > 7 * chart.n * delta
    upper = [box_maxima(block, -delta, Q(2)) for block in reply[:2]]
    assert all(min(a, b) < theta for a, b in zip(*upper, strict=True))
    labels = tuple(1 if a >= theta else -1 for a in upper[0])
    return labels, reply


def check_actual_margin():
    rhs, price = Q(3, 4), (3, 0)
    chart = ModularMotherChart(((Q(1), rhs),), (0,))
    labels, reply = soft_labels(chart, price)
    unscaled_logs = (0, -1)
    scores = tuple(a - p for a, p in zip(unscaled_logs, price, strict=True))
    assert scores == (-3, -1) and labels == (1, 1)
    legacy = exact_labels(reply[0], reply[2], chart.eps)
    assert legacy == (-1, 1)
    return {'rhs': str(rhs), 'price': price, 'surplus': scores, 'labels': labels, 'old_labels': legacy}


def split_market(menus, weights):
    amounts = Counter()
    for (h, menu), w in zip(menus, weights, strict=True):
        for offset, portion in enumerate((WEIGHT, 1 - WEIGHT)):
            amounts[h, shift(menu, offset)] += portion * w
    unit = lcm(*(w.denominator for w in amounts.values()))
    return [(h, int(w * unit), menu) for (h, menu), w in sorted(amounts.items())]


def choose_price(quotes):
    """Clear the full two-copy market on the exact clipped integer box."""
    bound = max(abs(b) for _, _, menu in quotes for _, b in menu)
    return min(product(range(-bound, bound + 1), repeat=2),
               key=lambda y: (market_energy(quotes, y), sum(map(abs, y)), y))


def cold_root(rhs, fanout):
    chart = ModularMotherChart(((Q(1), Q(rhs)),), (0,))
    assert not chart.learned
    menus = [(h, tuple(zip(slots, bids, strict=True)))
             for h, slots, bids in product((-1, 1), product(range(2), repeat=2),
                                           product((-1, 0, 1, 2), repeat=2))]
    funds = [Q(1)] * len(menus)
    prices, observed = [], []
    counts = Counter()
    for _ in range(fanout):
        quotes = split_market(menus, funds)
        proposal = choose_price(quotes)
        if not prices:
            assert proposal == (0, 0)
        rows = [(Representative(h, (), (), menu), w) for h, w, menu in quotes]
        certified, _, unresolved = price_certificate(rows, None, proposal)
        assert certified <= 0 and unresolved == 0
        for direction in product((-1, 1), repeat=2):
            assert sum(w * menu_gain(h, menu, proposal, direction) for h, w, menu in quotes) <= 0
            counts['clearing_checks'] += 1

        # In this depth-one tree the global leaf returns its only ancestor.
        returned = proposal
        labels, _ = soft_labels(chart, returned)
        if rhs == 0:
            assert labels == (1, -1)
        else:
            score = tuple(-rhs * x for x in returned)
            assert all(z == rhs for a, z in zip(score, labels, strict=True) if a >= max(score) - 2)
        direction = feedback(proposal, returned, labels)
        gains = [verified_payment(h, menu, proposal, direction) for h, menu in menus]
        assert sum(w * g for w, g in zip(funds, gains, strict=True)) <= 0
        updated = [w * (1 + (g - FEE / 2) / 16) for w, g in zip(funds, gains, strict=True)]
        assert min(updated) > 0 and sum(updated) <= sum(funds)
        counts['changed_from_plain_payment'] += sum(
            g != menu_gain(h, menu, proposal, direction)
            for (h, menu), g in zip(menus, gains, strict=True))
        counts['strict_initial_bounds'] += sum(
            g < old_bound(h, menu, proposal, direction)
            for (h, menu), g in zip(menus, gains, strict=True))
        counts['account_payments'] += len(updated)
        funds = updated
        prices.append(proposal)
        observed.append(labels)
    root = median(prices)
    certificate = original_certificate(rhs, root[0])
    assert len(set(prices)) > 1 and counts['changed_from_plain_payment']
    if rhs == 0:
        assert counts['strict_initial_bounds'] > 0
    return {'rhs': rhs, 'fanout': fanout, 'root': root, 'certificate': certificate, 'prices': prices,
            'distinct_labels': sorted(set(observed)), **dict(counts)}


def checks():
    short = cold_root(-1, 7)
    assert short['root'] == (0, 0) and short['certificate'] is None
    runs = [cold_root(rhs, 19) for rhs in (-1, 0, 1)]
    assert runs[0]['prices'][:7] == short['prices']
    assert [run['certificate'] for run in runs] == ['infeasible', 'feasible', 'feasible']
    return {'local_payments': check_local_cases(), 'cut_geometry': check_precut_geometry(),
            'near_maximum_label': check_actual_margin(), 'short_root_abstention': short,
            'actual_root_markets': runs}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
