"""Funded-child log sensitivity on realized LP traces, checked with rationals."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.check_block_cost import PARAMS, log_bounds
from research.stage21.full_market import CheckpointTree, best_price, median, menu_gain, weighted_leaf
from research.stage22.panel_trace import Settlement, cell, cut_histogram, group_and_point


@dataclass
class Probe:
    settlement: Settlement
    gains: tuple
    children: list
    child_returns: tuple
    returns: tuple


def realized_probe(tree, history, cash, park, rate):
    """Return prices and real capital, recording the realized unit multiplier."""
    pool = tree.pools[3]
    price, menus = best_price(pool, cash, history, tree.n)
    tree.quotes.add(price)
    path = (*history, price)
    sent = [rate * w for w in cash]
    child_cash = sent.copy()
    children = []
    if len(path) == tree.depth:
        output = weighted_leaf(path, tree.boosts)
    else:
        outputs = []
        for _ in range(tree.inner_fan):
            output, child_cash, child = realized_probe(tree, path, child_cash, park, rate)
            outputs.append(output)
            children.append(child)
        output = median(outputs)
    labels = tree.label(output)
    feedback = tuple((x > y) - (x < y) if x != y else z
                     for x, y, z in zip(output, price, labels, strict=True))
    gains = tuple(menu_gain(h, menu, price, feedback) for h, menu in menus)
    assert sum(w*g for w, g in zip(cash, gains, strict=True)) <= 0
    child_returns = tuple(w / entry for w, entry in zip(child_cash, sent, strict=True))
    assert all(u == prod(child.returns[i] for child in children) for i, u in enumerate(child_returns))
    factors = tuple(park[g] + rate*u for g, u in zip(gains, child_returns, strict=True))
    balances = [p*w for p, w in zip(factors, cash, strict=True)]
    assert sum(balances) <= sum(cash)
    return output, balances, Probe(Settlement(history, price, feedback), gains, children, child_returns, factors)


@lru_cache(None)
def near_log(x):
    """Rigorous log intervals on [1,2], from the positive atanh series."""
    assert 1 <= x <= 2
    z = (x-1) / (x+1)
    low = 2*sum(z**(2*j+1) / (2*j+1) for j in range(4))
    return low, low + 2*z**9/(9*(1-z*z))


def event_weights(probe, members, rate, lo, inherited=Q(1)):
    yield probe, inherited
    if not probe.children:
        return
    upper = max(probe.child_returns[i] for i in members)
    child_share = rate*upper/(lo + rate*upper)
    for child in probe.children:
        yield from event_weights(child, members, rate, lo, inherited*child_share)


def splitters(weights, tolerance):
    """Keep sufficient breakpoints for a rational-weight directional measure."""
    retained, mass = [], Q(0)
    for value, weight in sorted(weights.items()):
        mass += weight
        if mass > tolerance:
            retained.append(value)
            mass = Q(0)
    return retained


def compare_buckets(pool, members, group, measured, root, log_ratio):
    raw, weighted = defaultdict(Counter), defaultdict(Counter)
    for probe, weight in measured:
        taxes = cut_histogram(group, (probe.settlement,))
        for direction, offsets in taxes.items():
            raw[direction].update(offsets)
            weighted[direction].update({b: weight*m for b, m in offsets.items()})
    tolerance = Q(1, 1000)
    grids = [(key, splitters(w, tolerance)) for key, w in sorted(weighted.items())]
    bucket_returns = defaultdict(list)
    for i in members:
        _, point = group_and_point(pool[i])
        bucket_returns[cell(point, grids)].append(root.returns[i])
    for values in bucket_returns.values():
        ratio = max(values)/min(values)
        assert near_log(ratio)[1] <= log_ratio*len(grids)*tolerance
    return (sum(len(splitters(w,tolerance)) for w in raw.values()), sum(len(v) for _, v in grids))


def run(sign):
    fee = Q(1, 2**60)
    p = PARAMS[3]
    park = {g: (1-p.c)*(1+p.eta*(g-fee)) for g in (-1, 0, 1)}
    log_ratio = near_log(park[1]/park[-1])[0]
    # Three root probes, each with three funded probes, each with three leaves.
    tree = CheckpointTree(sign, 3, {0: 3}, long_fan=3, inner_fan=3, fee=fee)
    groups = defaultdict(list)
    for i, bidder in enumerate(tree.pools[3]):
        scope = tuple(j for j, bid in enumerate(bidder.bids) if bid is not None)
        pivot = None if bidder.pivot is None else bidder.pivot[:2]
        groups[bidder.side, scope, pivot].append(i)
    wealth = tree.units[3].copy()
    max_effective, pairs, raw_cuts, weighted_cuts = Q(0), 0, 0, 0
    for _ in range(3):
        _, wealth, root = realized_probe(tree, (), wealth, park, p.c)
        for group, members in groups.items():
            measured = list(event_weights(root, members, p.c, park[-1]))
            assert len(measured) == 13
            max_effective = max(max_effective, sum(w for _, w in measured))
            classes = {}
            for i in members:
                signature = tuple(event.gains[i] for event, _ in measured)
                if signature in classes:
                    assert classes[signature] == root.returns[i]
                classes[signature] = root.returns[i]
            for (a, u), (b, v) in combinations(classes.items(), 2):
                distance = sum(w for j, (_, w) in enumerate(measured) if a[j] != b[j])
                ratio = max(u/v, v/u)
                assert near_log(ratio)[1] <= log_ratio*distance
                pairs += 1
            raw, weighted = compare_buckets(tree.pools[3], members, group, measured, root, log_ratio)
            raw_cuts += raw
            weighted_cuts += weighted
    assert 1 < max_effective < Q(1000257,10**6)
    return {"sign": sign, "ordered_experts": int(sum(tree.units[3])), "groups": len(groups),
            "physical_events_per_probe": 13, "root_probes": 3, "checked_pairs": pairs,
            "effective_upper_in_millionths": (10**6*max_effective).__ceil__(),
            "unit_weight_cut_values": raw_cuts, "cash_weight_cut_values": weighted_cuts,
            "labels": tree.counts['actual label calls'], "distinct_quotes": len(tree.quotes)}


def check_hit_minimax():
    """Exact worst targets for uniform distinct menus and asymmetric ordered laws."""
    checked = 0
    for n in range(3, 9):
        for k in range(1, min(n, 4)):
            menus = list(combinations(range(n), k))
            records = list(product(range(n), repeat=k))
            weights = [1+sum((i+1)*(v+1)**2 for i, v in enumerate(row)) for row in records]
            for s in range(1, n):
                targets = [set(t) for t in combinations(range(n), s)]
                minimax = 1-Q(comb(n-s,k), comb(n,k))
                for t in targets:
                    assert Q(sum(bool(t.intersection(menu)) for menu in menus), len(menus)) == minimax
                hits = [sum(w for row, w in zip(records,weights,strict=True) if t.intersection(row))
                        for t in targets]
                assert Q(min(hits),sum(weights)) <= minimax
                checked += len(targets)
    return checked


def check():
    reports = [run(sign) for sign in (-1, 1)]
    assert all(row['labels'] == 39 and row['checked_pairs'] > 0 for row in reports)
    assert all(0 < row['cash_weight_cut_values'] < row['unit_weight_cut_values'] for row in reports)
    power_bounds = {3: Q(80,1000), 4: Q(78,1000), 5: Q(70,1000)}
    for k, params in PARAMS.items():
        # A winning payroll at a child whose own investment is returned in full.
        positive = 1+(1-params.c)*params.eta*(1-Q(1,2**60))
        assert positive**25 > 2 and params.r >= 2500 and params.c >= Q(1,2**16)
        lo = (1-params.c)*(1-params.eta*(1+Q(1,2**60)))
        effective = params.r*2*params.c/(lo+2*params.c)
        assert effective > 1 and log_bounds(effective)[1] < power_bounds[k]*log_bounds(params.r)[0]
    return {"real_traces": reports, "target_sets_checked": check_hit_minimax()}


if __name__ == '__main__':
    import json
    print(json.dumps(check(), sort_keys=True))
