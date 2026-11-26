"""Sparse signed-port version of the fixed-price market certificate.

The graph has two copies of every active-option type, two signed ports per
coordinate, and source/sink. Each option creates two arcs, avoiding the dense
compatibility clique. This implements only fixed-price balance/descent, not
the implicit price optimizer. All arithmetic is exact Fraction arithmetic.
"""
from collections import deque
from pathlib import Path
import json
import random
from market_flow import F, Expert, active_groups, payoff, fixed_price_certificate


def sparse_certificate(experts, prices):
    groups, weights = active_groups(experts, prices)
    h, n = len(groups), len(prices)
    source, sink = 2*h + 2*n, 2*h + 2*n + 1
    capacity = [dict() for _ in range(sink + 1)]
    total = sum(weights, F(0))

    def port(slot):
        i, sign = slot
        return 2*h + 2*i + int(sign == 1)

    def arc(u, v, amount):
        capacity[u][v] = capacity[u].get(v, F(0)) + amount

    for e, group in enumerate(groups):
        arc(source, e, weights[e])
        arc(h+e, sink, weights[e])
        for slot in group:
            if slot is None:
                arc(e, h+e, total)
            else:
                i, sign = slot
                arc(e, port(slot), total)
                arc(port((i, -sign)), h+e, total)
    residual = [row.copy() for row in capacity]
    for u, row in enumerate(capacity):
        for v in row:
            residual[v].setdefault(u, F(0))
    flow = F(0)
    while True:
        parent, queue = {source: None}, deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v, remaining in residual[u].items():
                if remaining > 0 and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            break
        path, v = [], sink
        while v != source:
            u = parent[v]
            path.append((u, v))
            v = u
        amount = min(residual[u][v] for u, v in path)
        for u, v in path:
            residual[u][v] -= amount
            residual[v][u] += amount
        flow += amount

    metrics = {"groups": h, "vertices": sink+1,
               "forward_arcs": sum(map(len, capacity))}
    if flow == total:
        allocation = [{s: F(0) for s in group} for group in groups]
        for e, group in enumerate(groups):
            for slot in group:
                if slot is None:
                    allocation[e][slot] = capacity[e][h+e] - residual[e][h+e]
                else:
                    i, sign = slot
                    left, right = port(slot), port((i, -sign))
                    allocation[e][slot] = (capacity[e][left] - residual[e][left]
                        + capacity[right][h+e] - residual[right][h+e]) / 2
        balance = [F(0)] * n
        for e, part in enumerate(allocation):
            assert sum(part.values(), F(0)) == weights[e]
            for slot, amount in part.items():
                assert amount >= 0 and slot in groups[e]
                if slot is not None:
                    balance[slot[0]] += slot[1] * amount
        assert balance == [0] * n
        return {"status": "balanced", "allocation": allocation, **metrics}

    chosen = {e for e in range(h) if e in parent}
    slots = {s for e in chosen for s in groups[e] if s is not None}
    neighbors = {e for e, group in enumerate(groups)
                 if (e in chosen and None in group) or
                 any(s is not None and (s[0], -s[1]) in slots for s in group)}
    deficit = sum((weights[e] for e in chosen), F(0)) - sum(
        (weights[e] for e in neighbors), F(0))
    assert deficit > 0
    direction = [int((i, 1) in slots) - int((i, -1) in slots) for i in range(n)]
    gain = sum((w * min(payoff(s, direction) for s in group)
                for w, group in zip(weights, groups)), F(0))
    assert gain >= deficit > 0
    return {"status": "descent", "direction": direction, "gain": gain,
            "hall_deficit": deficit, **metrics}


def run_checks():
    rng = random.Random(2026112606)
    counts = {"balanced": 0, "descent": 0}
    for _ in range(120):
        n = rng.randint(1, 5)
        experts = [Expert(F(rng.randint(1, 5), rng.randint(1, 3)),
                    tuple((rng.randrange(n), rng.choice((-1, 1)), rng.randint(-4, 5))
                          for _ in range(rng.randint(1, 4))))
                   for _ in range(rng.randint(1, 10))]
        prices = [F(rng.randint(-4, 4), 2) for _ in range(n)]
        sparse = sparse_certificate(experts, prices)
        dense = fixed_price_certificate(experts, prices)
        assert sparse["status"] == dense["status"]
        assert sparse["vertices"] == 2*sparse["groups"] + 2*n + 2
        # At most 4 active slots + outside: 2 capacity arcs + 8 port arcs + 1 outside.
        assert sparse["forward_arcs"] <= 11*sparse["groups"]
        counts[sparse["status"]] += 1
    report = {"cases": 120, "certificate_counts": counts,
              "dense_sparse_status_agrees": True,
              "exact_allocation_and_hall_checks": True,
              "sparse_graph_size_checked": True,
              "not_a_global_or_implicit_market_solver": True}
    Path(__file__).with_name("market_flow_ports_checks.json").write_text(
        json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    run_checks()
