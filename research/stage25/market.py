"""Exact small checks for the long integer cost scaling and market dual."""

from argparse import ArgumentParser
from collections import Counter, deque
from dataclasses import dataclass, replace
from fractions import Fraction
from itertools import product
from math import lcm
from pathlib import Path
from random import Random
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import menu_gain
from research.stage24 import pooled
from research.stage24.rates import MIXED, PARAMETERS, ledger
from research.stage24.tree import PARAMETERS as DORMANT_PARAMETERS, certify as certify_dormant
from tree_candidate import CERTIFICATES, certify as certify_five


@dataclass(frozen=True)
class Arc:
    tail: int
    head: int
    capacity: int
    cost: int


@dataclass(frozen=True)
class Residual:
    arc: Arc
    index: int
    direction: int


def residual_arcs(arcs, flow, costs):
    for i, (arc, used, cost) in enumerate(zip(arcs, flow, costs, strict=True)):
        if cost is None:
            continue
        if used < arc.capacity:
            yield Residual(Arc(arc.tail, arc.head, arc.capacity - used, cost), i, 1)
        if used > 0:
            yield Residual(Arc(arc.head, arc.tail, used, -cost), i, -1)


def relax(vertices, residual):
    """Bellman–Ford with an implicit zero-edge source to every vertex."""
    distances = [0] * vertices
    previous = [None] * vertices
    for _ in range(vertices):
        changed = None
        for edge in residual:
            arc = edge.arc
            value = distances[arc.tail] + arc.cost
            if value < distances[arc.head]:
                distances[arc.head] = value
                previous[arc.head] = edge
                changed = arc.head
        if changed is None:
            return distances, ()

    vertex = changed
    for _ in range(vertices):
        vertex = previous[vertex].arc.tail
    cycle, start = [], vertex
    while True:
        edge = previous[vertex]
        cycle.append(edge)
        vertex = edge.arc.tail
        if vertex == start:
            break
    assert sum(edge.arc.cost for edge in cycle) < 0
    return distances, cycle


def small_flow(vertices, arcs, initial=None):
    """Cycle cancellation for the checks, preserving the initial balances."""
    flow = [0] * len(arcs) if initial is None else list(initial)
    costs = [arc.cost for arc in arcs]
    while True:
        _, cycle = relax(vertices, list(residual_arcs(arcs, flow, costs)))
        if not cycle:
            return flow
        amount = min(edge.arc.capacity for edge in cycle)
        for edge in cycle:
            flow[edge.index] += edge.direction * amount


def potential_from_flow(vertices, residual, solve):
    """Recover shortest distances via one flow with unit demand at each vertex."""
    source = vertices
    arcs = [Arc(source, v, vertices, 0) for v in range(vertices)]
    arcs.extend(Arc(r.arc.tail, r.arc.head, vertices, r.arc.cost) for r in residual)
    initial = [1] * vertices + [0] * len(residual)
    optimum = solve(vertices + 1, arcs, initial)

    outgoing = [[] for _ in range(vertices + 1)]
    for arc, used in zip(arcs, optimum, strict=True):
        if used:
            outgoing[arc.tail].append(arc)
    distances = [None] * vertices + [0]
    pending = deque([source])
    while pending:
        u = pending.popleft()
        for arc in outgoing[u]:
            distance = distances[u] + arc.cost
            if distances[arc.head] is None:
                distances[arc.head] = distance
                pending.append(arc.head)
            else:
                assert distance == distances[arc.head]
    assert all(d is not None for d in distances)
    return distances[:vertices]


def unpack_nonpositive_digits(digits):
    """Carry signed potential increments from the low end, then form one integer."""
    raw = bytearray((len(digits) + 7) // 8)
    carry = 0
    for bit, digit in enumerate(reversed(digits)):
        assert digit <= 0
        carry -= digit
        raw[bit // 8] |= (carry & 1) << (bit % 8)
        carry >>= 1
    return -(int.from_bytes(raw, "little") + (carry << len(digits)))


def cost_scaling(vertices, arcs, solve=small_flow, *, audit=False):
    """The scaling wrapper calls only integer flow problems with short costs."""
    assert vertices > 0
    assert all(0 <= a.tail < vertices and 0 <= a.head < vertices and a.capacity >= 0 for a in arcs)
    width = max((abs(a.cost).bit_length() for a in arcs), default=0)
    packed = [abs(a.cost).to_bytes((width + 7) // 8, "little") for a in arcs]
    signs = [(a.cost > 0) - (a.cost < 0) for a in arcs]
    distance_bound = vertices**2
    drop_threshold = distance_bound + 1
    flow = [0] * len(arcs)
    reduced = [0] * len(arcs)
    digits = [[] for _ in range(vertices)]
    prefix = [0] * len(arcs)
    unfrozen = len(arcs)
    stats = Counter()

    for bit in range(width - 1, -1, -1):
        if unfrozen == 0:
            break
        updated = []
        for i, (value, bits, sign) in enumerate(zip(reduced, packed, signs, strict=True)):
            digit = sign * ((bits[bit // 8] >> (bit % 8)) & 1)
            if audit:
                prefix[i] = 2 * prefix[i] + digit
            updated.append(None if value is None else 2 * value + digit)
        old_residual = list(residual_arcs(arcs, flow, updated))
        assert all(edge.arc.cost >= -1 for edge in old_residual)
        stats["one_bit_negative_arcs"] += sum(edge.arc.cost == -1 for edge in old_residual)
        short = [edge for edge in old_residual if edge.arc.cost <= vertices]
        correction = solve(vertices, [edge.arc for edge in short])
        for edge, delta in zip(short, correction, strict=True):
            flow[edge.index] += edge.direction * delta
        assert all(0 <= value <= a.capacity for value, a in zip(flow, arcs, strict=True))

        new_residual = list(residual_arcs(arcs, flow, updated))
        assert all(edge.arc.cost >= -vertices for edge in new_residual)
        for_potential = [edge for edge in new_residual if edge.arc.cost <= distance_bound]
        step = potential_from_flow(vertices, for_potential, solve)
        assert all(-distance_bound <= d <= 0 for d in step)
        for values, d in zip(digits, step, strict=True):
            values.append(d)

        for i, (value, arc) in enumerate(zip(updated, arcs, strict=True)):
            if value is None:
                continue
            current = value + step[arc.tail] - step[arc.head]
            if abs(current) > drop_threshold:
                assert flow[i] == (0 if current > 0 else arc.capacity)
                reduced[i] = None
                unfrozen -= 1
                stats["frozen_arcs"] += 1
                stats["frozen_at_capacity"] += (current < 0 and arc.capacity > 0)
            else:
                reduced[i] = current

        stats["phases"] += 1
        if audit:
            phase_potential = [unpack_nonpositive_digits(d) for d in digits]
            for i, edge in enumerate(arcs):
                cost = prefix[i] + phase_potential[edge.tail] - phase_potential[edge.head]
                if reduced[i] is None:
                    assert abs(cost) > drop_threshold
                else:
                    assert cost == reduced[i]
                assert flow[i] == edge.capacity or cost >= 0
                assert flow[i] == 0 or cost <= 0

    padding = width - stats["phases"]
    potential = [unpack_nonpositive_digits(d) << padding for d in digits]
    balances = Counter()
    for arc, used in zip(arcs, flow, strict=True):
        balances[arc.tail] -= used
        balances[arc.head] += used
        final_cost = arc.cost + potential[arc.tail] - potential[arc.head]
        assert used == arc.capacity or final_cost >= 0
        assert used == 0 or final_cost <= 0
    assert all(v == 0 for v in balances.values())
    return flow, potential, stats


def market_energy(menus, price):
    return sum(w * max(0, *(bid - h * price[i] for i, bid in menu))
               for h, w, menu in menus if menu)


def scaled_price(menus, goods, *, audit=False):
    bank = goods + len(menus)
    large = 1 + sum(weight for _, weight, _ in menus)
    arcs = []
    for e, (side, weight, menu) in enumerate(menus, goods):
        if weight == 0 or not menu:
            continue
        assert weight > 0 and side in (-1, 1)
        arcs.append(Arc(bank, e, weight, 0) if side > 0 else Arc(e, bank, weight, 0))
        for item, bid in menu:
            arcs.append(Arc(e, item, large, -bid) if side > 0 else Arc(item, e, large, -bid))
    flow, potentials, stats = cost_scaling(bank + 1, arcs, audit=audit)
    bound = max((abs(v) for _, _, menu in menus for _, v in menu), default=0)
    price = tuple(max(-bound, min(bound, potentials[bank] - potentials[i])) for i in range(goods))
    optimum = -sum(arc.cost * value for arc, value in zip(arcs, flow, strict=True))
    assert market_energy(menus, price) == optimum
    return price, optimum, stats


def exhaustive_flow(vertices, arcs):
    best = 0
    for candidate in product(*(range(arc.capacity + 1) for arc in arcs)):
        balances = [0] * vertices
        for arc, used in zip(arcs, candidate, strict=True):
            balances[arc.tail] -= used
            balances[arc.head] += used
        if not any(balances):
            best = min(best, sum(arc.cost * used for arc, used in zip(arcs, candidate, strict=True)))
    return best


def check_flow():
    rng, counts = Random(25_000), Counter()
    bound = (1 << (4096 + 1)) + 39
    networks = [
        (3, [Arc(0, 1, 2, 0), Arc(1, 2, 2, 0), Arc(2, 0, 2, -bound)]),
        (3, [Arc(0, 1, 2, bound), Arc(1, 2, 2, -bound), Arc(2, 0, 2, -1)]),
        (2, [Arc(0, 1, 0, 91), Arc(0, 1, 2, -4), Arc(0, 1, 1, 3),
             Arc(1, 0, 3, 1), Arc(1, 0, 2, 3), Arc(1, 0, 0, -90)]),
        (2, []),
        (1, [Arc(0, 0, 2, -46), Arc(0, 0, 2, 4)]),
    ]
    for case in range(192):
        vertices = rng.randint(2, 5)
        span = 1 << (96 if case % 8 == 0 else 4)
        arcs = [Arc(rng.randrange(vertices), rng.randrange(vertices),
                    rng.randrange(3), rng.randint(-span, span))
                for _ in range(rng.randint(3, 7))]
        networks.append((vertices, arcs))
    for vertices, arcs in networks:
        flow, _, stats = cost_scaling(vertices, arcs, audit=True)
        price = sum(a.cost * f for a, f in zip(arcs, flow, strict=True))
        assert price == exhaustive_flow(vertices, arcs)
        counts.update(stats)
        counts["exhaustive_circulations"] += 1
    assert counts["frozen_at_capacity"] > 0
    return counts


def check_markets():
    rng, counts = Random(25_001), Counter()
    for case in range(72):
        goods = 2 + (case % 3 == 0)
        shift = rng.randint(70, 1040) if case % 4 == 0 else 0
        offset = (1 << shift) - 1
        menus = []
        for e in range(2 + case % 7):
            side = rng.choice((-1, 1))
            menu = [(rng.randrange(goods), rng.randint(-8, 8) + side * offset)
                    for _ in range(rng.randrange(5))]
            menus.append((side, rng.randrange(7), menu))
        price, optimum, stats = scaled_price(menus, goods, audit=True)
        _, reference = circulation_price(menus, goods)
        assert optimum == reference
        if shift == 0:
            assert optimum == min(market_energy(menus, p)
                                  for p in product(range(-8, 9), repeat=goods))
            counts["exhaustive_price_grids"] += 1
        for feedback in product((-1, 1), repeat=goods):
            assert sum(w * menu_gain(h, menu, price, feedback) for h, w, menu in menus) <= 0
            counts["all_feedback_settlements"] += 1
        counts["reference_markets"] += 1
        counts.update(stats)
    return counts


def check_empty_histories():
    counts = Counter()

    def choose(menus, goods):
        # For this small zero-tolerance replay, use exactly the original
        # rational test masses. The theorem uses bounded quantized capacities.
        common = lcm(*(w.denominator for _, w, _ in menus))
        integer = [(h, int(w * common), menu) for h, w, menu in menus]
        price, optimum, stats = scaled_price(integer, goods)
        real_value = Fraction(optimum, common)
        assert real_value == market_energy(menus, price)
        total = sum(w for _, w, _ in menus)
        units = len(menus) << 64
        banks = [(h, int(units * w / total), menu) for h, w, menu in menus]
        quantized, _, _ = scaled_price(banks, goods)
        missing = total * (units - sum(cap for _, cap, _ in banks)) / units
        assert 0 <= missing <= total / (1 << 64)
        counts["strictly_rounded_real_markets"] += missing > 0
        for feedback in product((-1, 1), repeat=goods):
            assert sum(w * menu_gain(h, menu, price, feedback) for h, w, menu in menus) <= 0
            assert sum(cap * menu_gain(h, menu, quantized, feedback)
                       for h, cap, menu in banks) <= 0
            assert sum(w * menu_gain(h, menu, quantized, feedback)
                       for h, w, menu in menus) <= missing
            counts["real_market_feedback"] += 1
            counts["quantized_real_market_feedback"] += 1
        counts["real_markets"] += 1
        counts.update(stats)
        return price, real_value

    with patch.object(pooled, "circulation_price", choose):
        full = pooled.run(-1, record=False)
        projected = pooled.run(1, lower_arity=True, scalar_bits=4,
                               quantiles=2, child_quantiles=32, record=False)
        profitable = pooled.run(1, lower_arity=True, child_fan=17, tie_values=(0,), record=False)
    cases = [full, projected, profitable]
    assert sum(r["real_quotes"] for r in cases) == counts["real_markets"] == 77
    for run in (full, projected):
        assert set(run["signed_target_returns"]) == {-1, 0, 1}
    assert profitable["profitable_child_groups"] == 2
    return counts, [run["signed_target_returns"] for run in cases]


def check_delayed_quantized_histories():
    from research.stage22 import closed_pricing

    counts = Counter()

    def select(banks, goods, units):
        assert sum(weight for _, weight, _ in banks) <= units
        price, value, stats = scaled_price(banks, goods)
        counts["scaling_phases"] += stats["phases"]
        counts["quantized_quotes"] += 1
        return price, value, 0  # The replaced selector reports unit-flow augmentations.

    reports = []
    with patch.object(closed_pricing, "grid_price", select):
        for side in (-1, 1):
            report = closed_pricing.run_market(side)
            assert report["actual LP calls"] == 42
            assert report["markets with strictly rounded capacity"] == 41
            assert report["full-pool feedback checks"] == 168
            counts["rounded_markets"] += report["markets with strictly rounded capacity"]
            counts["all_feedback_checks"] += report["full-pool feedback checks"]
            reports.append((side, report["actual LP calls"], report["published wealth tables"]))
    assert counts["quantized_quotes"] == 84
    return counts, reports


def check_dormant_returns():
    rng, counts = Random(25_002), Counter()
    fee = Fraction(1, 2**61)
    grid = Fraction(1, 2**96)
    bank_size = 4
    for slots in (5, 6, 7):
        p = DORMANT_PARAMETERS.get(slots, PARAMETERS[slots])
        idle = p.c / (1 - p.c)
        h = p.c / (3 - 2 * p.c)
        assert h <= (idle / 2) / (1 + idle / 2)
        assert p.c * grid <= (1 - p.c) * p.eta * fee
        for _ in range(160):
            # Every projected child group uses the same pivot level and hence
            # the same idle fraction, even when several parent groups merge.
            group_cash = [Fraction(rng.randint(1, 32), rng.randint(1, 32))
                          for _ in range(3 * bank_size)]
            idle_fraction = [Fraction(1, 2)] * (bank_size // 2) + [Fraction(0)] * (bank_size // 2)
            stakes = [
                sum(p.c * (1 - idle_fraction[u]) * cash
                    for j, cash in enumerate(group_cash) if j % bank_size == u)
                for u in range(bank_size)
            ]
            children = [Fraction(rng.randrange(10), rng.randint(1, 20)) for _ in stakes]
            if not any(children):
                children[0] = 1
            total = sum(stakes)
            children = [f * total / sum(children) * Fraction(rng.randint(1, 4), 4)
                        for f in children]
            assert sum(children) <= total
            ceiling = [child / stake for child, stake in zip(children, stakes, strict=True)]
            rounded = [(r // grid) * grid for r in ceiling]
            real_paid, ideal_paid = 0, 0
            for j, cash in enumerate(group_cash):
                u = j % bank_size
                hold = idle_fraction[u]
                credit = p.c * cash * (hold + (1 - hold) * rounded[u])
                ideal = p.c * cash * (hold + (1 - hold) * ceiling[u])
                gain = rng.choice((-1, 0, 1)) if hold == 0 else 0
                assert (1 - p.c) * cash * (1 + p.eta * (gain - fee)) + credit >= (
                    (1 - p.c) * cash * (1 + p.eta * (gain - 2 * fee)) + ideal
                )
                assert hold * p.c * cash <= credit <= ideal
                real_paid += credit
                ideal_paid += ideal
                counts["strict_group_rounding"] += credit < ideal
                counts["idle_holdouts"] += hold > 0
                counts["group_fee_checks"] += 1
            expected = sum(children) + sum(p.c * idle_fraction[j % bank_size] * cash
                                           for j, cash in enumerate(group_cash))
            assert real_paid <= ideal_paid == expected <= p.c * sum(group_cash)
            counts["pooled_balance_checks"] += 1
    return counts


def check_schedule():
    queries, time, peak, credit = ledger(MIXED, bits=False, calibration=11)
    margin = Fraction(1, 4096)
    assert all(margin < 80 * quota / blocks for _, blocks, quota in MIXED)
    assert all(slots + 5 + margin <= slots + 5 + 80 * quota / blocks
               for slots, blocks, quota in MIXED)
    assert queries == Fraction("34.545274")
    assert time == Fraction("47.545274") and peak == Fraction("20.25") and credit > 1

    fan, charge, rate = CERTIFICATES[5]
    certify_five(5)
    parameters = dict(DORMANT_PARAMETERS)
    parameters[5] = replace(PARAMETERS[5], r=fan, sigma=charge, a_upper=rate)
    for slots in (6, 7):
        certify_dormant(slots, parameters[slots])
    assert all(parameters[k - 1].rho <= parameters[k].rho for k in (6, 7))
    assert all(1 + p.reserve / (1 - p.rho) < 12 for p in parameters.values())
    schedule = ((7, 65536, Fraction("29.47859951")),
                (6, 8192, Fraction("1.03598562")),
                (5, 128, Fraction("0.01011805")))
    prefix, credit = Fraction(4), Fraction(0)
    terms = [Fraction(89, 4)]
    for slots, blocks, quota in schedule:
        scan = slots + 5 + 80 * quota / blocks
        assert slots + 5 + margin < scan < Fraction(81, 4)
        credit += quota / parameters[slots].a_upper
        prefix += quota
        terms.append(2 + prefix + scan)
    terms.append(2 + prefix + 11)
    assert credit > 1
    assert prefix == Fraction("34.52470318")
    assert max(terms) == Fraction("47.52470318")
    return {"unchanged_tree_total": "47.545274", "funded_dormant_queries": "34.52470318",
            "funded_dormant_total": "47.52470318", "peak": "20.25"}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--delayed", action="store_true", help="also run the Stage 22 quantized delayed market")
    args = parser.parse_args()
    print("circulation:", dict(check_flow()))
    print("market:", dict(check_markets()))
    counts, returns = check_empty_histories()
    print("empty-history market:", dict(counts), returns)
    print("dormant capital:", dict(check_dormant_returns()))
    print("explicit-bit schedule:", check_schedule())
    if args.delayed:
        counts, reports = check_delayed_quantized_histories()
        print("delayed quantized market:", dict(counts), reports)
