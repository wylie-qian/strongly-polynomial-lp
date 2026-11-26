"""Exact fixed-price market certificates, using rational max flow.

This is an executable finite-expert prototype of the Stage 6 structural lemma.
It does not enumerate or implement the paper's implicit expert pool, and it is
not a replacement for the whole LP algorithm. A failed balance test returns a
strict local descent direction; no bound on repeated descent steps is claimed.

Run this file to reproduce the exact checks in market_flow_checks.json.
Python standard library only. All numerical decisions use Fraction.
"""
from collections import deque
from dataclasses import dataclass
from fractions import Fraction as F
from pathlib import Path
import json
import random


@dataclass(frozen=True)
class Expert:
    weight: F
    # An option is (coordinate, sign, bid); outside option 0 is implicit.
    options: tuple


def utilities(expert, prices):
    out = {None: F(0)}
    for i, sign, bid in expert.options:
        assert sign in (-1, 1)
        key = (i, sign)
        val = F(bid) - sign * prices[i]
        # Repeated options on a slot can be reduced to their largest bid.
        out[key] = max(out.get(key, val), val)
    return out


def objective(experts, prices):
    return sum((e.weight * max(utilities(e, prices).values()) for e in experts), F(0))


def slot_key(slot):
    return (-1, 0) if slot is None else slot


def active_groups(experts, prices):
    weights = {}
    for e in experts:
        assert e.weight > 0
        values = utilities(e, prices)
        best = max(values.values())
        key = tuple(sorted((s for s, u in values.items() if u == best), key=slot_key))
        weights[key] = weights.get(key, F(0)) + e.weight
    return list(weights), list(weights.values())


def compatible(left, right, same):
    # The outside option supplies a self-loop, not edges to other groups.
    if same and None in left:
        return (None, None)
    for slot in left:
        if slot is not None:
            i, sign = slot
            opposite = (i, -sign)
            if opposite in right:
                return slot, opposite
    return None


def max_flow(capacity, source, sink):
    """Edmonds--Karp with exact rational capacities, including residual cut."""
    size = len(capacity)
    residual = [row[:] for row in capacity]
    total = F(0)
    while True:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v in range(size):
                if residual[u][v] > 0 and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            return total, residual, set(parent)
        path = []
        v = sink
        while v != source:
            u = parent[v]
            path.append((u, v))
            v = u
        amount = min(residual[u][v] for u, v in path)
        for u, v in path:
            residual[u][v] -= amount
            residual[v][u] += amount
        total += amount


def payoff(slot, direction):
    return F(0) if slot is None else slot[1] * direction[slot[0]]


def fixed_price_certificate(experts, prices):
    """Return balanced active allocation or a certified strict descent step."""
    groups, weights = active_groups(experts, prices)
    count = len(groups)
    source, sink = 2 * count, 2 * count + 1
    capacity = [[F(0) for _ in range(sink + 1)] for _ in range(sink + 1)]
    total = sum(weights, F(0))
    links = {}
    for e in range(count):
        capacity[source][e] = weights[e]
        capacity[count + e][sink] = weights[e]
        for f in range(count):
            pair = compatible(groups[e], groups[f], e == f)
            if pair is not None:
                links[e, f] = pair
                capacity[e][count + f] = total
    value, residual, reachable = max_flow(capacity, source, sink)
    if value == total:
        allocation = [{s: F(0) for s in group} for group in groups]
        for (e, f), (slot, opposite) in links.items():
            flow = capacity[e][count + f] - residual[e][count + f]
            allocation[e][slot] += flow / 2
            allocation[f][opposite] += flow / 2
        balance = [F(0)] * len(prices)
        for e, part in enumerate(allocation):
            assert sum(part.values(), F(0)) == weights[e]
            for slot, mass in part.items():
                assert mass >= 0 and slot in groups[e]
                if slot is not None:
                    i, sign = slot
                    balance[i] += sign * mass
        assert balance == [0] * len(prices)
        return {"status": "balanced", "groups": groups, "weights": weights,
                "allocation": allocation}

    chosen = {e for e in range(count) if e in reachable}
    neighbors = {f for (e, f) in links if e in chosen}
    deficit = sum((weights[e] for e in chosen), F(0)) - sum(
        (weights[e] for e in neighbors), F(0))
    assert deficit > 0
    slots = {s for e in chosen for s in groups[e] if s is not None}
    direction = []
    for i in range(len(prices)):
        positive, negative = (i, 1) in slots, (i, -1) in slots
        direction.append(int(positive) - int(negative))
    gains = [min(payoff(slot, direction) for slot in group) for group in groups]
    gain = sum((w * g for w, g in zip(weights, gains)), F(0))
    assert gain >= deficit > 0

    # The first future tie with an inactive option gives an exact safe step.
    steps = []
    for e in experts:
        values = utilities(e, prices)
        best = max(values.values())
        active_gain = min(payoff(s, direction) for s, u in values.items() if u == best)
        for slot, u in values.items():
            rate = active_gain - payoff(slot, direction)
            if u < best and rate > 0:
                steps.append((best - u) / rate)
    assert steps  # Otherwise the nonnegative objective would decrease forever.
    step = min(steps)
    assert step > 0
    before = objective(experts, prices)
    for amount in (step / 2, step):
        after_prices = [p + amount * d for p, d in zip(prices, direction)]
        assert objective(experts, after_prices) == before - amount * gain
    return {"status": "descent", "groups": groups, "weights": weights,
            "hall_set": sorted(chosen), "neighbors": sorted(neighbors),
            "deficit": deficit, "direction": direction, "gain": gain, "step": step}


def run_checks():
    examples = [
        ([Expert(F(1), ((0, 1, 1),)), Expert(F(1), ((0, -1, 1),))], [F(0)]),
        ([Expert(F(2), ((0, 1, 1),)), Expert(F(1), ((0, -1, 1),))], [F(0)]),
        ([Expert(F(1), ((0, 1, 1), (0, -1, 1)))], [F(0)]),
        ([Expert(F(1), ((0, 1, 0),)), Expert(F(1), ((0, -1, 1),))], [F(0)]),
    ]
    rng = random.Random(20261126)
    for _ in range(240):
        n = rng.randint(1, 4)
        experts = []
        for _ in range(rng.randint(1, 8)):
            options = tuple((rng.randrange(n), rng.choice((-1, 1)), rng.randint(-3, 4))
                            for _ in range(rng.randint(1, 5)))
            experts.append(Expert(F(rng.randint(1, 5), rng.randint(1, 3)), options))
        prices = [F(rng.randint(-4, 4), 2) for _ in range(n)]
        examples.append((experts, prices))
    counts = {"balanced": 0, "descent": 0}
    for experts, prices in examples:
        result = fixed_price_certificate(experts, prices)
        counts[result["status"]] += 1

    original = [Expert(F(1), ((0, 1, 0),)), Expert(F(1), ((0, 1, 2),)),
                Expert(F(3, 2), ((0, -1, 0),))]
    averaged = [Expert(F(2), ((0, 1, 1),)), Expert(F(3, 2), ((0, -1, 0),))]
    assert objective(original, [F(0)]) == 2
    assert objective(original, [F(1)]) == F(5, 2)
    assert objective(averaged, [F(0)]) == 2
    assert objective(averaged, [F(1)]) == F(3, 2)
    assert fixed_price_certificate(original, [F(0)])["status"] == "balanced"
    assert fixed_price_certificate(original, [F(1)])["status"] == "descent"
    assert fixed_price_certificate(averaged, [F(1)])["status"] == "balanced"
    report = {
        "cases": len(examples), "certificate_counts": counts,
        "arithmetic": "fractions.Fraction throughout",
        "checked": ["active allocation mass", "coordinate balance",
                    "strict Hall deficit", "descent gain lower bound",
                    "exact affine decrease to the first inactive tie",
                    "averaging bids changes the optimum"],
        "not_checked": ["implicit expert implementation", "asymptotic global solver",
                        "number of successive price updates", "whole LP correctness"],
    }
    Path(__file__).with_name("market_flow_checks.json").write_text(
        json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    run_checks()
