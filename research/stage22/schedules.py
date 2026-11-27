"""Exact certificates for the root-probe panel budgets, including peak costs.

Every exponent and every leaf-growth test uses a Fraction. Run at the repository
root with python3 -B research/stage22/schedules.py, optionally adding --rows.
"""

import argparse
from heapq import heappop, heappush
import json
import sys
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.check_block_cost import (
    PARAMS,
    SUMMARY_FAST,
    Parameters,
    ceil_display,
    certify_parameters,
    schedule_cost,
)
from research.stage21.check_market_summary import circulation_price


F = Fraction
B = 4
RESTART = F(81, 4)
SHARED_RESTART = F(89, 4)
PHASES = 2
CALIBRATION = 13
TWO_SLOTS = Parameters(
    F(155029, 500000), F(148797, 100000), F(23121, 524288), 27363,
    F(1257079, 34359738368), F(10593, 62500), F(84531, 1000000),
    F(49236723, 1000000), F(22861, 20000000), F(83521, 10**9), 14192, F(656, 5),
)
PARAMETERS = {2: TWO_SLOTS, **PARAMS}
FEEDBACK_BITS = {3: 22, 4: 28, 5: 32}


@dataclass(frozen=True)
class Case:
    name: str
    panels: bool
    short: bool
    capped: bool
    claimed: str
    quotas: tuple
    directed_short: bool = False
    core_flow: bool = False
    timing: str = "direct"
    denominator: int = 100


# Per entry: menu slots, hundredths of a local proposal-count exponent.
CASES = (
    Case("panels-mixed", True, False, False, "69.70",
         ((5,1554),(5,1243),(5,994),(4,919),(4,690))),
    Case("panels-short", True, True, False, "73.48",
         ((5,1424),(5,1187),(5,989),(5,824),(4,756),(3,656))),
    Case("panels-short-directed", True, True, False, "72.67",
         ((5,1532),(5,1227),(5,981),(5,785),(5,628),(3,614)), directed_short=True),
    Case("panels-mixed-peak23", True, False, True, "88.19",
         ((5,740),(5,740),(5,740),(5,740),(5,740),(5,739),(5,740),(5,740),(5,740),(4,660))),
    Case("panels-short-peak23", True, True, True, "100.52",
         ((4,750),(4,750),(4,750),(4,750),(4,750),(5,660),(5,660),(5,660),(5,660),
          (4,750),(4,750),(3,654))),
    Case("flat-mixed", False, False, False, "79.65",
         ((5,1433),(5,1146),(4,1171),(4,878),(3,912),(2,925))),
    Case("flat-short", False, True, False, "82.87",
         ((5,1417),(5,1134),(4,1159),(4,869),(3,902),(3,602),(2,652))),
    Case("flat-mixed-peak23", False, False, True, "115.86",
         ((3,950),)*9 + ((3,812),(3,541))),
    Case("flat-short-peak23", False, True, True, "139.39",
         ((3,750),)*15 + ((3,563),(2,613))),
)

CORE_SHORT = Case("panels-short-directed-core", True, True, False, "72.44",
                  ((5,1528),(5,1223),(5,978),(5,783),(4,708),(4,524)),
                  directed_short=True, core_flow=True)
CASES += (CORE_SHORT,)
CASES += (
    Case("immediate-mixed", True, False, True, "71.46",
         ((5,1499),(5,1235),(4,1173),(4,899),(3,840)), timing="immediate"),
    Case("immediate-short-directed-core", True, True, True, "73.58",
         ((5,1465),(5,1206),(5,980),(5,796),(4,729),(3,657)),
         directed_short=True, core_flow=True, timing="immediate"),
    Case("immediate-short-exact-core", True, True, True, "75.04",
         ((5,1377),(5,1179),(5,993),(5,835),(4,778),(3,692)),
         core_flow=True, timing="immediate"),
)
CASES += tuple(
    replace(case, name="pipelined-"+case.name, timing="pipelined", capped=True)
    for case in (CASES[0], CASES[1], CASES[2], CORE_SHORT)
)
CASES += (Case("pipelined-factor-short-core", True, True, True, "71.33",
               ((5,15598),(5,12478),(5,9982),(4,9066),(3,8066)),
               directed_short=True, core_flow=True, timing="factor", denominator=1000),)


def evaluate(case):
    rows = []
    prefix, gain = F(0), F(0)
    price_bits = B if case.short else 0
    total = {"all_restarts": SHARED_RESTART}
    peak = {"failed_restart": RESTART, "calibration": F(CALIBRATION),
            "coordinate_medians": F(1+B+price_bits)}
    schedule_end = sum((F(quota, case.denominator) for _, quota in case.quotas), F(0))
    for i, (k, quota) in enumerate(case.quotas):
        x = F(quota, case.denominator)
        ell = x-B
        assert ell > 0
        groups = k+1
        gain += ell / PARAMETERS[k].a_upper
        previous = prefix
        prefix += x
        exact_inside_probe = case.short and case.panels and not case.directed_short
        width = max(B, ell) if exact_inside_probe else price_bits
        flow_charge = k+7 if case.core_flow and case.short else 2*groups+price_bits
        if case.timing != "direct":
            tail = schedule_end-prefix
            h = F(FEEDBACK_BITS[k], 100) if i+1 < len(case.quotas) else F(0)
            if case.timing == "immediate":
                per_instance_cells = groups+B+(k+h)*ell+width
                worst_cells = groups+(k+h)*ell+width-tail
                worst_history = groups+ell+price_bits
            elif case.timing == "pipelined":
                per_instance_cells = groups+B+k*ell+width
                worst_cells = groups+(k-1+h)*ell+width-tail
                # All quantile selections go into the delayed panel builder.
                # One observed separation updates a persistent root in polylog.
                worst_history = groups+price_bits
            else:
                assert case.timing == "factor" and case.short and case.core_flow
                g = k//2
                coarse_bucket = F(B, k-g)
                per_instance_cells = groups+B+max(k*ell+coarse_bucket, B+(g+1)*ell)
                ordinary_event = max((k-1)*ell+coarse_bucket, B+g*ell)
                worst_cells = groups+ordinary_event+h*ell-tail
                worst_history = groups+price_bits
        elif case.panels:
            per_instance_cells = groups+B+k*ell+width
            worst_cells = groups+k*ell+width
            # A direct sort of all the physical threshold occurrences is valid
            # in the peak bound. Only price bits, not wealth bits, are compared.
            worst_history = groups+x+price_bits
        else:
            per_instance_cells = groups+k*x+width
            worst_cells = groups+(k-1)*x+width
            worst_history = groups+price_bits
        instance_count = PHASES+previous
        quote_count = PHASES+prefix
        forest = {
            "index": instance_count+per_instance_cells,
            "flow": quote_count+flow_charge,
            "scan": quote_count+groups+width,
            "history": quote_count+groups+price_bits,
        }
        local_peak = {
            "index": worst_cells, "history": worst_history,
            "flow": flow_charge, "scan": groups+width,
        }
        for key, value in forest.items():
            total[key] = max(total.get(key, F(0)), value)
        for key, value in local_peak.items():
            peak[key] = max(peak.get(key, F(0)), value)
        rows.append((k, x, ell, width, prefix, forest, local_peak))
    total["calibration"] = PHASES+prefix+CALIBRATION
    total["serial_and_medians"] = PHASES+prefix+1+B
    assert gain > 1
    assert ceil_display(max(total.values())) == case.claimed
    assert not case.capped or max(peak.values()) <= 23
    if case.timing in ("pipelined", "factor"):
        assert max(peak.values()) == RESTART
    if case.timing == "factor":
        assert max(total.values()) == F(21397, 300) and gain == F(1652904829841, 1652894939465)
    return rows, gain, prefix, total, peak


def grid_price(menus, items, units):
    """Integer-weight pricing by shortest paths. Input banks sum to at most units."""
    source, sink = items+len(menus), items+len(menus)+1
    size = sink+1
    arcs = []
    for e, (side, weight, bids) in enumerate(menus, items):
        arcs.append((source, e, 0, weight) if side == 1 else (e, sink, 0, weight))
        for item, bid in bids:
            arcs.append((e, item, -bid, units+1) if side == 1 else (item, e, -bid, units+1))
    arcs.append((source, sink, 0, units+1))
    flow = [0]*len(arcs)

    def residual():
        graph = [[] for _ in range(size)]
        for index, (u, v, cost, cap) in enumerate(arcs):
            sent = flow[index]
            if cap > sent:
                graph[u].append((v, cost, cap-sent, index, 1))
            if sent:
                graph[v].append((u, -cost, sent, index, -1))
        return graph

    graph = residual()
    # Initially every non-bypass path follows the order banks+, goods, banks-.
    order = [source] + [items+j for j, m in enumerate(menus) if m[0] == 1]
    order += list(range(items)) + [items+j for j, m in enumerate(menus) if m[0] == -1] + [sink]
    pot = [0]*size
    for u in order:
        for v, cost, *_ in graph[u]:
            pot[v] = min(pot[v], pot[u]+cost)
    amount = iterations = 0
    while amount < units:
        graph = residual()
        dist, previous = [None]*size, [None]*size
        dist[source] = 0
        queue = [(0, source)]
        while queue:
            du, u = heappop(queue)
            if du != dist[u]:
                continue
            for v, cost, cap, index, sign in graph[u]:
                reduced = cost+pot[u]-pot[v]
                assert reduced >= 0
                dv = du+reduced
                if dist[v] is None or dv < dist[v]:
                    dist[v], previous[v] = dv, (u, cap, index, sign)
                    heappush(queue, (dv, v))
        cutoff = dist[sink]
        assert cutoff is not None
        pot = [p+(cutoff if d is None else min(d, cutoff)) for p, d in zip(pot, dist)]
        delta, vertex, path = units-amount, sink, []
        while vertex != source:
            vertex, cap, index, sign = previous[vertex]
            delta = min(delta, cap)
            path.append((index, sign))
        for index, sign in path:
            flow[index] += sign*delta
        amount += delta
        iterations += 1
    assert iterations <= units
    # At most half the summed bank capacities can be real positive/negative
    # paired flow. The dummy edge has positive residual capacity both ways.
    assert 0 < flow[-1] < units+1 and pot[source] == pot[sink]
    for u, out in enumerate(residual()):
        assert all(cost+pot[u]-pot[v] >= 0 for v, cost, *_ in out)
    prices = tuple(pot[source]-pot[i] for i in range(items))
    value = -sum(edge[2]*f for edge, f in zip(arcs, flow))
    return prices, value, iterations


def capacity_checks():
    totals = {"markets": 0, "replies": 0, "capacity_losses": 0, "augmentations": 0}
    for seed in range(32):
        rng = Random(220800+seed)
        items, count = 2, 3+seed % 5
        menus = []
        for j in range(count):
            side = 1 if not seed or j % 2 == 0 else -1
            bids = [(i, rng.randint(-6, 6)) for i in range(items) if rng.randrange(5)]
            if bids and j == 2:
                bids.append((bids[0][0], rng.randint(-6, 6)))
            menus.append((side, F(rng.randrange(1, 9), 2**rng.randrange(7)), bids))
        wealth = sum(w for _, w, _ in menus)
        # A visible grid error on toy instances exercises the loss accounting.
        units = 3*count+1
        integer_menus = [(s, int(units*w/wealth), bids) for s, w, bids in menus]
        price, value, steps = grid_price(integer_menus, items, units)
        _, comparison = circulation_price(integer_menus, items)
        assert value == comparison
        energy = sum(w * max([0]+[bid-side*price[i] for i, bid in bids])
                     for side, w, bids in integer_menus)
        loss = sum((w/wealth-F(v, units)) for (_,w,_), (_,v,_) in zip(menus, integer_menus))
        assert energy == value and 0 <= loss < F(count, units)
        for feedback in product((-1, 0, 1), repeat=items):
            original, quantized = F(0), F(0)
            for (side, weight, bids), (_, scaled, _) in zip(menus, integer_menus):
                options = [(0,0)]+[(bid-side*price[i], side*feedback[i]) for i,bid in bids]
                highest = max(utility for utility, _ in options)
                gain = min(g for utility, g in options if utility == highest)
                original += gain*weight/wealth
                quantized += gain*F(scaled, units)
            assert quantized <= 0 and abs(original-quantized) <= loss and original <= loss
            totals["replies"] += 1
        totals["markets"] += 1
        totals["augmentations"] += steps
        totals["capacity_losses"] += loss > 0
    assert totals["capacity_losses"] > 0
    return totals


def check():
    for k, params in PARAMETERS.items():
        certify_parameters(k, params)
        if k in FEEDBACK_BITS:
            assert 2**(100*k) < params.r**FEEDBACK_BITS[k] and 2**k < params.r
    previous = schedule_cost("summary", CALIBRATION, SUMMARY_FAST)
    assert tuple(ceil_display(x) for x in previous[:2]) == ("79.75", "83.75")
    cases = {}
    for case in CASES:
        rows, gain, prefix, total, peak = evaluate(case)
        cases[case.name] = {
            "total": ceil_display(max(total.values())),
            "peak": ceil_display(max(peak.values())),
            "total_exact": str(max(total.values())),
            "peak_exact": str(max(peak.values())),
            "proposal_exponent": ceil_display(prefix),
            "leaf_gain": str(gain),
            "widths": [ceil_display(row[3]) for row in rows],
            "total_terms": {k: ceil_display(v) for k, v in total.items()},
            "peak_terms": {k: ceil_display(v) for k, v in peak.items()},
        }
    return {"previous": ["79.75", "83.75"], "cases": cases, "grid_prices": capacity_checks()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", action="store_true", help="display all exact block-level maxima")
    parser.add_argument("--json", action="store_true", help="display exact certificates as JSON")
    options = parser.parse_args()
    result = check()
    if options.json:
        print(json.dumps(result, indent=2))
    else:
        print("stage21", *result["previous"])
        for case in CASES:
            entry = result["cases"][case.name]
            print(case.name, "total", entry["total"], "peak", entry["peak"],
                  "proposals", entry["proposal_exponent"], "leaf gain", entry["leaf_gain"])
            if options.rows:
                for k, x, ell, width, prefix, total, peak in evaluate(case)[0]:
                    print(f"  slots={k} x={x} ell={ell} width={width} prefix={prefix}",
                          "total", " ".join(ceil_display(v) for v in total.values()),
                          "peak", " ".join(ceil_display(v) for v in peak.values()))
        print("quantized representative markets", result["grid_prices"])
