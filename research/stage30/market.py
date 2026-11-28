"""Exact finite checks for a short clearing assignment and a shared-band price lift."""

from bisect import bisect_right
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
import json
from math import lcm
from pathlib import Path
from random import Random
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import menu_gain
from research.stage25.market import Arc, Residual, market_energy, relax, small_flow
from research.stage27.flow import axes
from research.stage28.market import Representative, price_certificate, winner_set
from research.stage29 import pay


@dataclass(frozen=True)
class Attempt:
    status: str
    price: tuple | None
    upper: int | None = None
    unsafe: int | None = None
    cycle: tuple = ()


@dataclass(frozen=True)
class Cell:
    slots: int
    shift_id: int
    edges: tuple


def short_cell_bids(values, cells, drop_bits):
    """Read each shared endpoint once, and take least potentials in the widened boxes."""
    prefixes = [value >> drop_bits for value in values]
    widening = int(drop_bits > 0)
    bids = []
    for cell in cells:
        size = cell.slots + 1
        distances = [[0 if i == j else None for j in range(size)] for i in range(size)]
        for u, v, key in cell.edges:
            bound = prefixes[key] + widening
            old = distances[u][v]
            distances[u][v] = bound if old is None else min(bound, old)
        for pivot in range(size):
            for u in range(size):
                for v in range(size):
                    left, right = distances[u][pivot], distances[pivot][v]
                    if left is not None and right is not None:
                        current = distances[u][v]
                        total = left + right
                        distances[u][v] = total if current is None else min(total, current)
        assert all(distances[u][u] == 0 and distances[u][0] is not None for u in range(size))
        shift = prefixes[cell.shift_id]
        bids.append(tuple(shift - distances[u][0] for u in range(1, size)))
    return bids


def proxy_assignment(rows, bids, goods):
    """Use the small integral flow reference to keep the allocation of every slot."""
    bank = goods + len(rows)
    large = 1 + sum(amount for _, amount in rows)
    arcs, boundaries = [], []
    for row, ((rep, amount), values) in enumerate(zip(rows, bids, strict=True)):
        menu = goods + row
        boundaries.append(len(arcs))
        if rep.side == 1:
            arcs.append(Arc(bank, menu, amount, 0))
            arcs.extend(Arc(menu, i, large, -b) for i, b in zip(rep.slots, values, strict=True))
        else:
            arcs.append(Arc(menu, bank, amount, 0))
            arcs.extend(Arc(i, menu, large, -b) for i, b in zip(rep.slots, values, strict=True))
    boundaries.append(len(arcs))
    flow = small_flow(bank + 1, arcs)
    answer, balance = [], Counter()
    for (rep, amount), start, stop in zip(rows, boundaries[:-1], boundaries[1:], strict=True):
        allocation = (amount - flow[start], *flow[start + 1:stop])
        assert all(a >= 0 for a in allocation) and sum(allocation) == amount
        for i, count in zip(rep.slots, allocation[1:], strict=True):
            balance[i] += rep.side * count
        answer.append(allocation)
    assert not any(balance.values())
    return answer


def band_table(cuts, goods, bound):
    """Assign a short rank to all candidate bounds for each directed good pair."""
    choices, by_edge = {}, defaultdict(set)
    for direction, ends in cuts.items():
        side, high_good, low_good = direction
        span = bound if low_good < 0 else 2 * bound
        low_good = goods if low_good < 0 else low_good
        for band in range(len(ends) + 1):
            lo = max(-span, ends[band - 1]) if band else -span
            hi = min(span, ends[band] - 1) if band < len(ends) else span
            if lo > hi:
                continue
            for forward, limit in ((True, hi), (False, -lo)):
                tail, head = low_good, high_good
                if forward != (side == 1):
                    tail, head = head, tail
                by_edge[tail, head].add(limit)
                choices[direction, band, forward] = (tail, head), limit
    for i in range(goods):
        by_edge[goods, i].add(bound)
        by_edge[i, goods].add(bound)
    ranks = {pair: {value: rank for rank, value in enumerate(sorted(values))}
             for pair, values in by_edge.items()}
    entries = {key: (pair, ranks[pair][limit], limit) for key, (pair, limit) in choices.items()}
    box_entries = [(pair, ranks[pair][bound], bound) for i in range(goods)
                   for pair in ((goods, i), (i, goods))]
    return entries, box_entries


def lift_price(rows, cuts, goods, bound, allocations):
    entries, box_entries = band_table(cuts, goods, bound)
    strongest = {pair: (rank, limit, None) for pair, rank, limit in box_entries}
    for row, ((rep, _), allocation) in enumerate(zip(rows, allocations, strict=True)):
        for (u, v), direction, band in zip(axes(len(rep.slots)), rep.directions(), rep.bands,
                                           strict=True):
            for forward, selected in ((True, v), (False, u)):
                if not allocation[selected]:
                    continue
                pair, rank, limit = entries[direction, band, forward]
                existing = strongest.get(pair)
                if existing is None or rank < existing[0]:
                    strongest[pair] = rank, limit, (row, selected, u if forward else v)

    sources = []
    edges = []
    for (tail, head), (_, limit, source) in strongest.items():
        edges.append(Residual(Arc(tail, head, 1, limit), len(sources), 1))
        sources.append(source)
    potential, cycle = relax(goods + 1, edges)
    if cycle:
        proof = tuple((r.arc.tail, r.arc.head, r.arc.cost, sources[r.index]) for r in cycle)
        assert all(left[0] == right[1] for left, right in zip(proof, proof[1:] + proof[:1]))
        assert sum(cost for _, _, cost, _ in proof) < 0
        return None, proof
    assert all(potential[r.arc.head] - potential[r.arc.tail] <= r.arc.cost for r in edges)
    return tuple(v - potential[goods] for v in potential[:goods]), ()


def try_price(rows, cuts, goods, bound, bids, fee):
    total = sum(amount for _, amount in rows)
    if not total:
        return Attempt('accepted', (0,) * goods, 0, 0)
    allocations = proxy_assignment(rows, bids, goods)
    price, cycle = lift_price(rows, cuts, goods, bound, allocations)
    if cycle:
        return Attempt('negative_cycle', None, cycle=cycle)

    upper, _, unsafe = price_certificate(rows, cuts, price)
    assert upper <= 2 * unsafe
    status = 'accepted' if upper <= fee * total else 'cut_rejected'
    return Attempt(status, price, upper, unsafe)


def fixture(menus, cuts=None, offsets=None):
    """Prepare the finite records, with singleton cells for the known physical menus."""
    core = [(side, weight, tuple(menu)) for side, weight, menu in menus]
    derived = defaultdict(set)
    for side, _, menu in core:
        for u, v in axes(len(menu)):
            vi, vb = menu[v - 1]
            ui, ub = menu[u - 1] if u else (-1, 0)
            value = vb - ub
            derived[side, vi, ui].update((value, value + 1))
    if cuts is None:
        cuts = {direction: tuple(sorted(ends)) for direction, ends in derived.items()}

    endpoints, cells, rows = {}, [], []
    offsets = [0] * len(core) if offsets is None else offsets
    for (side, weight, menu), offset in zip(core, offsets, strict=True):
        slots = tuple(i for i, _ in menu)
        values = tuple(bid for _, bid in menu)
        provisional = Representative(side, slots, (), menu)
        bands, original_edges = [], []
        for (u, v), direction in zip(axes(len(menu)), provisional.directions(), strict=True):
            value = values[v - 1] - (values[u - 1] if u else 0)
            bands.append(bisect_right(cuts[direction], value))
            normalized = value if u else value - offset
            for tail, head, bound in ((u, v, normalized), (v, u, -normalized)):
                original_edges.append((tail, head, endpoints.setdefault(bound, len(endpoints))))
        rows.append((Representative(side, slots, tuple(bands), menu), weight))
        cells.append(Cell(len(slots), endpoints.setdefault(offset, len(endpoints)), tuple(original_edges)))
    bound = max((abs(value) for _, _, menu in core for _, value in menu), default=0)
    return rows, cuts, bound, tuple(endpoints), cells


def audit_feedbacks(rows, price):
    return [sum(weight * menu_gain(rep.side, rep.menu, price, z) for rep, weight in rows)
            for z in product((-1, 1), repeat=len(price))]


def check_exact_lifts():
    rng, stats = Random(3007), Counter()
    for i in range(120):
        goods = 1 + i % 4
        wide = 1 << (375 if i % 2 else 3)
        menus = [(rng.choice((-1, 1)), rng.randrange(8),
                  tuple((rng.randrange(goods), wide * rng.randrange(-2, 3) + rng.randrange(-2, 3))
                        for _ in range(6))) for _ in range(2 + i % 11)]
        offsets = [wide * rng.randrange(-2, 3) + j for j in range(len(menus))]
        rows, cuts, bound, endpoints, cells = fixture(menus, offsets=offsets)
        bids = short_cell_bids(endpoints, cells, 0)
        assert bids == [tuple(b for _, b in menu) for _, _, menu in menus]
        result = try_price(rows, cuts, goods, bound, bids, 0)
        assert result.status == 'accepted' and result.unsafe == 0
        all_feedbacks = audit_feedbacks(rows, result.price)
        assert result.upper == max(all_feedbacks) <= 0
        _, optimum = circulation_price(menus, goods)
        assert market_energy(menus, result.price) == optimum
        stats['markets'] += 1
        stats['feedbacks'] += len(all_feedbacks)
        stats['zero_capacity_rows'] += sum(weight == 0 for _, weight, _ in menus)
        stats['exit_good_ties'] += sum(-1 in winners and len(winners) > 1 for side, _, menu in menus
                                      if (winners := winner_set(side, menu, result.price)))
    assert stats['zero_capacity_rows'] and stats['exit_good_ties']
    assert try_price([], {}, 3, 7, (), 0) == Attempt('accepted', (0, 0, 0), 0, 0)
    return dict(stats)


def check_coarse_failure():
    report = Counter()
    for q in (8, 64, 512, 4096):
        high = 1 << (q + 4)
        menus = [(1, 1, ((0, high + 1),) * 6), (-1, 1, ((0, -high),) * 6)]
        rows, cuts, bound, endpoints, cells = fixture(menus)
        keys_only = [(Representative(r.side, r.slots, r.bands, ()), w) for r, w in rows]
        for shift in sorted({1, 2, q // 2, q, q + 4}):
            probe = short_cell_bids(endpoints, cells, shift)
            assert probe[0][0] + probe[1][0] == -1
            failure = try_price(keys_only, cuts, 1, bound, probe, 0)
            assert failure.status == 'negative_cycle' and failure.price is None
            assert len(failure.cycle) == 2 and sum(e[2] for e in failure.cycle) == -1
            assert all(source is not None and source[1] == 0 for *_, source in failure.cycle)
            report['strict_short_flow_failures'] += 1
        bids = short_cell_bids(endpoints, cells, 0)
        assert [b[0] for b in bids] == [high + 1, -high]
        recovered = try_price(keys_only, cuts, 1, bound, bids, 0)
        fallback, _ = circulation_price(menus, 1)
        assert recovered.status == 'accepted' and high <= recovered.price[0] <= high + 1
        assert max(audit_feedbacks(rows, fallback)) <= 0
        assert max(audit_feedbacks(rows, recovered.price)) <= 0
        report['full_precision_recoveries'] += 1

        # With both prices strictly inside a coarse bin, even the signed
        # endpoint prefixes coincide after swapping the bid and the ask.
        observations = []
        for bid, ask in ((high + 1, high + 2), (high + 2, high + 1)):
            pair = [(1, 1, ((0, bid),) * 6), (-1, 1, ((0, -ask),) * 6)]
            rows, cuts, _, endpoints, cells = fixture(pair)
            observations.append(tuple(tuple((u, v, endpoints[idx] >> q) for u, v, idx in cell.edges)
                                      for cell in cells))
            both_exit = [(1, 0, 0, 0, 0, 0, 0)] * 2
            both_trade = [(0, 1, 0, 0, 0, 0, 0)] * 2
            for allocation, feasible in ((both_exit, bid < ask), (both_trade, bid > ask)):
                price, cycle = lift_price(rows, cuts, 1, high + 3, allocation)
                assert (price is not None) == feasible
                if feasible:
                    assert max(audit_feedbacks(rows, price)) <= 0
                else:
                    assert sum(edge[2] for edge in cycle) == -1
        assert observations[0] == observations[1]
        report['identical_prefix_pairs_with_opposite_decisions'] += 1
    return dict(report)


def check_cut_gate():
    plus, minus, internal = (1, 0, -1), (-1, 0, -1), (1, 0, 0)
    cuts = {plus: (-8, -7, -2, 3), minus: (-8, -7), internal: (0, 1), (-1, 0, 0): (0, 1)}
    baseline = [(1, 2048, ((0, -8),) * 6), (-1, 2048, ((0, -8),) * 6)]
    menus = [(1, 1, ((0, 1),) * 6)]
    rows, cuts, bound, endpoints, cells = fixture(menus + baseline, cuts)
    accepted = try_price(rows, cuts, 1, bound, short_cell_bids(endpoints, cells, 2), F(1, 16))
    assert accepted == Attempt('accepted', (0,), 1, 1)
    assert max(audit_feedbacks(rows, accepted.price)) == 1
    rows, cuts, bound, endpoints, cells = fixture(menus, cuts)
    rejected = try_price(rows, cuts, 1, bound, short_cell_bids(endpoints, cells, 2), F(1, 16))
    assert rejected == Attempt('cut_rejected', (0,), 1, 1)
    return {'accepted_with_bounded_uncertainty': accepted.unsafe,
            'rejected_without_the_band_budget': rejected.unsafe}


def check_cold_tree():
    stats = Counter()

    def short_and_lift(menus, goods):
        unit = lcm(*(F(w).denominator for _, w, _ in menus))
        padded = [(h, int(w * unit), tuple(menu) + (menu[-1],) * (6 - len(menu)))
                  for h, w, menu in menus]
        rows, cuts, bound, endpoints, cells = fixture(padded)
        keys_only = [(Representative(r.side, r.slots, r.bands, ()), w) for r, w in rows]
        bids = short_cell_bids(endpoints, cells, 0)
        result = try_price(keys_only, cuts, goods, bound, bids, 0)
        assert result.status == 'accepted' and result.unsafe == 0
        values = audit_feedbacks(rows, result.price)
        assert result.upper == max(values) <= 0
        stats['accepted_prices'] += 1
        stats['feedback_checks'] += len(values)
        return result.price, market_energy(menus, result.price)

    with patch.object(pay, 'circulation_price', short_and_lift):
        reports = [pay.real_tree(side) for side in (-1, 1)]
    assert [r['certificate'] for r in reports] == ['infeasible', 'feasible']
    assert stats['accepted_prices'] == sum(r['actual_quotes'] for r in reports)
    return {'checks': dict(stats), 'actual_trees': reports}


def checks():
    return {'exact_lifts': check_exact_lifts(), 'wide_failure': check_coarse_failure(),
            'cut_gate': check_cut_gate(), 'empty_history': check_cold_tree()}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
