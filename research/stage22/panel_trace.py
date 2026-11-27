"""Close the compressed two-level market on prices from the real LP oracle.

Enumerate the full small expert pool as an independent reference.  This test
uses integer projections, dyadic wealth, and strict comparisons throughout.
The two-level tree has an ordinary invested child below its long root.
"""

from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.full_market import CheckpointTree, best_price, median, menu_gain, weighted_leaf
from research.stage21.check_block_cost import PARAMS
from research.stage22.rank_history import add, retained


@dataclass(frozen=True)
class Settlement:
    path: tuple
    price: tuple
    feedback: tuple


@dataclass
class Panel:
    probes: int
    events: tuple
    factors: list
    before: dict
    after: dict


def group_and_point(expert):
    items = tuple(i for i, bid in enumerate(expert.bids) if bid is not None)
    offset = 0 if expert.pivot is None else expert.pivot[2]
    pivot = None if expert.pivot is None else expert.pivot[:2]
    return (expert.side, items, pivot), {i: expert.bids[i]-offset for i in items} | {-1: 0}


def cut_histogram(group, events):
    side, items, pivot = group
    counts = defaultdict(Counter)
    for event in events:
        if pivot is not None and pivot[0] >= len(event.path):
            continue
        ancestor = 0 if pivot is None else event.path[pivot[0]][pivot[1]]
        offsets = {-1: 0} | {i: side*(event.price[i]-ancestor) for i in items}
        payouts = {-1: 0} | {i: side*event.feedback[i] for i in items}
        for i, j in combinations((-1, *items), 2):
            if payouts[i] != payouts[j]:
                counts[i, j][offsets[i]-offsets[j]] += 1
    return counts


def advance_versions(before, groups, events):
    after = before.copy()
    for group in groups:
        for pair, tally in cut_histogram(group, events).items():
            key = group, pair
            for value, count in tally.items():
                after[key] = add(after.get(key), value, count)
    return after


def cell(point, thresholds):
    # Equality has its own bucket, including when cuts are repeated.
    return tuple(bisect_left(values, point[i]-point[j]) + bisect_right(values, point[i]-point[j])
                 for (i, j), values in thresholds)


def geometric_minorant(panel, groups, tolerance, stats):
    budget = int(tolerance * panel.probes)
    lower = panel.factors.copy()
    for group, members in groups.items():
        # Get cut values from two prefix versions. Direct sorting of the raw
        # interval occurs only below, to verify the ranks independently.
        thresholds = []
        reference = cut_histogram(group, panel.events)
        for pair in combinations((-1, *group[1]), 2):
            key = group, pair
            keep = retained(panel.before.get(key), panel.after.get(key), budget)
            ordered = sorted(reference[pair].elements())
            assert keep == list(dict.fromkeys(ordered[budget::budget+1]))
            if keep:
                thresholds.append((pair, keep))
        cells = defaultdict(list)
        for index, point in members:
            cells[cell(point, thresholds)].append(index)
        for indices in cells.values():
            floor = min(lower[i] for i in indices)
            for i in indices:
                # Every changing comparison is attached to an actual event.
                # Incoming values may already be lower bounds from two child panels.
                if lower[i] > floor:
                    stats["strictly lowered entries"] += 1
                lower[i] = floor
        stats["nonempty cells across panel builds"] += len(cells)
        stats["retained directional cut values"] += sum(len(v) for _, v in thresholds)
    return Panel(panel.probes, panel.events, lower, panel.before, panel.after)


def append_probe(stack, factors, events, groups, tolerance, stats):
    before = stack[-1].after if stack else {}
    panel = geometric_minorant(Panel(1, events, factors, before, advance_versions(before, groups, events)),
                               groups, tolerance, stats)
    while stack and stack[-1].probes == panel.probes:
        left = stack.pop()
        joined = [a*b for a, b in zip(left.factors, panel.factors, strict=True)]
        panel = geometric_minorant(Panel(left.probes + panel.probes, left.events + panel.events,
                                          joined, left.before, panel.after), groups, tolerance, stats)
        stats["binary merges"] += 1
    stack.append(panel)


def run_case(sign, tolerance, root_probes=9, child_probes=3):
    k = 3
    fee = F(1, 2**60)
    tree = CheckpointTree(sign, 2, {0: k}, long_fan=root_probes, inner_fan=child_probes, fee=fee)
    pool, units, pars = tree.pools[k], tree.units[k], PARAMS[k]
    groups = defaultdict(list)
    for i, expert in enumerate(pool):
        group, point = group_and_point(expert)
        groups[group].append((i, point))
    park = {g: (1-pars.c)*(1+pars.eta*(g-fee)) for g in (-1, 0, 1)}
    ratio = park[1]/park[-1]
    stats, stack = Counter(), []
    exact, wealth = units.copy(), units.copy()
    root_prices, all_prices, outputs = [], set(), []
    # At most three option pairs for N=2 (two real options and the outside).
    pair_count = 3

    def settle(path, price, returned, menus, stakes):
        label = tree.label(returned)
        feedback = tuple((x > y)-(x < y) if x != y else z
                         for x, y, z in zip(returned, price, label, strict=True))
        gains = [menu_gain(side, menu, price, feedback) for side, menu in menus]
        assert sum(w*g for w, g in zip(stakes, gains, strict=True)) <= 0
        stats["settlements checked"] += 1
        return gains, Settlement(path, price, feedback)

    for t in range(1, root_probes+1):
        price, menus = best_price(pool, wealth, (), tree.n)
        all_prices.add(price)
        root_prices.append(price)
        sent = [pars.c*w for w in wealth]
        child_wealth, child_unit = sent.copy(), [F(1)] * len(pool)
        children, events = [], []
        for _ in range(child_probes):
            child_price, child_menus = best_price(pool, child_wealth, (price,), tree.n)
            all_prices.add(child_price)
            result = weighted_leaf((price, child_price), tree.boosts)
            gains, event = settle((price,), child_price, result, child_menus, child_wealth)
            events.append(event)
            children.append(result)
            multipliers = [park[g]+pars.c for g in gains]
            child_wealth = [w*m for w, m in zip(child_wealth, multipliers, strict=True)]
            child_unit = [w*m for w, m in zip(child_unit, multipliers, strict=True)]
        assert child_wealth == [w*m for w, m in zip(sent, child_unit, strict=True)]
        returned = median(children)
        outputs.append(returned)
        gains, event = settle((), price, returned, menus, wealth)
        factors = [park[g]+pars.c*u for g, u in zip(gains, child_unit, strict=True)]
        actual = [park[g]*w+v for g, w, v in zip(gains, wealth, child_wealth, strict=True)]
        assert actual == [w*m for w, m in zip(wealth, factors, strict=True)]
        assert sum(actual) <= sum(wealth)
        exact = [w*m for w, m in zip(exact, factors, strict=True)]
        append_probe(stack, factors, (*events, event), groups, tolerance, stats)
        wealth = units.copy()
        for panel in stack:
            wealth = [w*m for w, m in zip(wealth, panel.factors, strict=True)]
        assert all(0 < w <= a for w, a in zip(wealth, actual, strict=True))
        # Closed-form worst deficit: each probe occurs in at most bit_length(t)
        # live-panel generations, each costing at most tolerance * pair_count.
        budget = (tolerance * t * t.bit_length() * pair_count).__ceil__()
        bound = ratio**budget
        assert all(v <= w*bound for v, w in zip(exact, wealth, strict=True))
        if tolerance == 0:
            assert exact == wealth
        stats["expert prefix comparisons"] += len(pool)
    return {"sign": sign, "bucket budget per probe": str(tolerance),
            "result": median(outputs), "root prices": root_prices,
            "distinct physical proposals": len(all_prices), "represented experts": int(sum(units)),
            **dict(stats)}


def check():
    reports = [run_case(sign, tol) for sign in (-1, 1) for tol in (F(0), F(4))]
    assert all(row["binary merges"] == 7 and row["settlements checked"] == 36 for row in reports)
    assert all(row.get("strictly lowered entries", 0) > 0 for row in reports
               if row["bucket budget per probe"] == "4")
    return reports


if __name__ == "__main__":
    for report in check():
        print(report)
