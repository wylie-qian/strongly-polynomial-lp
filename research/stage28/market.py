"""Finite checks for sampled clearing and exact all-feedback certificates."""

from bisect import bisect_right
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import ceil, floor
from pathlib import Path
from random import Random
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage14.check_market import minimum_cut
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import menu_gain
from research.stage24.cold import ray
from research.stage27.flow import Group, Prior, axes, common_cuts, mass, refine
from research.stage27.rates import certified_trees, decimal9, UNIT


def winner_set(side, menu, price):
    scores = [(0, -1), *((bid - side * price[i], i) for i, bid in menu)]
    high = max(value for value, _ in scores)
    return frozenset(i for value, i in scores if value == high)


def feedback_cut(winners, goods):
    """Return the maximum integer-weighted payoff and an attaining feedback."""
    capacities = Counter()
    total = 0
    for side, options, amount in winners:
        capacities[side, options - {-1}] += (2 - (-1 in options)) * amount
        total += amount

    source, sink = goods, goods + 1
    finite = sum(capacities.values())
    hard = 1 + finite
    arcs = []
    for node, ((side, options), amount) in enumerate(capacities.items(), goods + 2):
        if side == 1:
            arcs.append((source, node, amount))
            arcs.extend((node, i, hard) for i in options)
        else:
            arcs.append((node, sink, amount))
            arcs.extend((i, node, hard) for i in options)
    cut, reachable = minimum_cut(goods + 2 + len(capacities), arcs, source, sink)
    return finite - total - cut, tuple(1 if i in reachable else -1 for i in range(goods))


@dataclass(frozen=True)
class Representative:
    side: int
    slots: tuple
    bands: tuple
    menu: tuple

    def directions(self):
        return tuple((self.side, self.slots[v - 1], self.slots[u - 1] if u else -1)
                     for u, v in axes(len(self.slots)))


def band_comparisons(cuts, price):
    """Compute wide comparisons once per direction, before the short scan."""
    positions = {}
    for (side, v, u), ends in cuts.items():
        threshold = side * (price[v] - (price[u] if u >= 0 else 0))
        at = bisect_right(ends, threshold)
        singleton = 0 < at < len(ends) and ends[at] - ends[at - 1] == 1
        positions[side, v, u] = at, singleton
    return positions


def certified_winners(rep, positions):
    options = set(range(len(rep.slots) + 1))
    for (u, v), direction, band in zip(axes(len(rep.slots)), rep.directions(), rep.bands,
                                       strict=True):
        at, singleton = positions[direction]
        if band == at and not singleton:
            return None
        if band < at:
            options.discard(v)
        if band > at:
            options.discard(u)
    assert options
    return frozenset(rep.slots[i - 1] if i else -1 for i in options)


def price_certificate(rows, cuts, price):
    positions = band_comparisons(cuts, price) if cuts is not None else None
    safe, unsafe = [], 0
    for rep, amount in rows:
        if positions is None:
            choices = winner_set(rep.side, rep.menu, price)
        else:
            choices = certified_winners(rep, positions)
        if choices is None:
            unsafe += amount
        else:
            safe.append((rep.side, choices, amount))
    gain, feedback = feedback_cut(safe, len(price))
    return gain + unsafe, feedback, unsafe


def quantize(weights, tolerance):
    total = sum(weights)
    if not total:
        return [0] * len(weights), F(0)
    scale = ceil(len(weights) / tolerance)
    unit = total / scale
    return [int(w / unit) for w in weights], unit


def draw_candidate(rows, prefix, goods, rng, sample_size):
    sampled = Counter(bisect_right(prefix, rng.randrange(prefix[-1]))
                      for _ in range(sample_size))
    menus = [(rows[j][0].side, amount, rows[j][0].menu) for j, amount in sampled.items()]
    price, _ = circulation_price(menus, goods)
    return price, len(sampled)


def sampled_price(rows, cuts, goods, rng, sample_size, fee, stats, attempts=160):
    """Clear a sample, then certify the full market independently of the sample."""
    prefix = []
    for _, amount in rows:
        prefix.append((prefix[-1] if prefix else 0) + amount)
    if not prefix or not prefix[-1]:
        return (0,) * goods

    for _ in range(attempts):
        price, support = draw_candidate(rows, prefix, goods, rng, sample_size)
        upper, _, unsafe = price_certificate(rows, cuts, price)
        stats['candidate_prices'] += 1
        stats['bad_band_candidates'] += unsafe > 0
        stats['sampled_support'] += support
        if upper <= fee * prefix[-1]:
            return price
        stats['rejected_prices'] += 1
    raise AssertionError('no certified price in the finite trial budget')


def check_cuts(rng):
    count = Counter()
    for case in range(160):
        goods = 2 + case % 6
        scale = 1 << (950 if case % 2 else 4)
        price = tuple(scale * rng.randint(-2, 2) + rng.randint(-2, 2) for _ in range(goods))
        markets = []
        for index in range(1 + case % 15):
            side = rng.choice((-1, 1))
            slots = tuple(rng.randrange(goods) for _ in range(index % 8))
            menu = tuple((i, side * price[i] + rng.choice((-2, -1, 0, 0, 1, 2))) for i in slots)
            markets.append((side, menu, rng.randrange(1, 25)))
        winners = [(h, winner_set(h, menu, price), a) for h, menu, a in markets]
        actual, witness = feedback_cut(winners, goods)
        values = {z: sum(a * menu_gain(h, menu, price, z) for h, menu, a in markets)
                  for z in product((-1, 1), repeat=goods)}
        assert values[witness] == max(values.values()) == actual
        count['markets'] += 1
        count['feedback_checks'] += len(values)
        count['exit_and_goods_ties'] += sum(-1 in opts and len(opts) > 1 for _, opts, _ in winners)
        count['positive_maxima'] += actual > 0
        if actual > 0:
            def energy(y):
                return sum(a * max((0, *(bid - h * y[i] for i, bid in menu)))
                           for h, menu, a in markets)

            # On integer bids the first unit step in a +/-1 direction can
            # cross a two-unit comparison at one half. Check the derivative
            # at a smaller rational step, including near-canceling scores.
            step = F(1, 3)
            moved = tuple(y + step * z for y, z in zip(price, witness, strict=True))
            assert energy(moved) - energy(price) == -step * actual
            count['descent_directions'] += 1
    assert count['exit_and_goods_ties'] and count['positive_maxima']
    return dict(count)


def check_marginal_counterexample():
    first = ((2, 2), (1, 0), (0, 1))
    second = ((2, 1), (1, 2), (0, 0))
    directions = (lambda a, b: a, lambda a, b: b, lambda a, b: a - b)
    for value in directions:
        assert Counter(value(*p) for p in first) == Counter(value(*p) for p in second)
    payoffs = [sum(menu_gain(1, tuple(enumerate(bids)), (0, 0), (1, 1)) for bids in pool)
               for pool in (first, second)]
    assert payoffs == [3, 2]
    return {'equal_marginals': len(directions), 'total_payoffs': payoffs}


def check_bands(rng):
    stats = Counter()
    goods, fee, rounding = 3, F(1, 3), F(1, 70)
    for case in range(16):
        radius = (1 << (190 if case % 2 else 8)) + 31
        prior = Prior(tuple(sorted({-2 * radius, -radius, -3, -2, 0, 1, 5, radius,
                                    2 * radius + 1})))
        box = ((-radius, radius + 1),) * 3
        groups = []
        for side, pivot in product((-1, 1), range(3)):
            slots = (0, 0) if case % 4 == 0 and pivot == 0 else (pivot, (pivot + 1) % goods)
            shift = 0 if pivot == 0 else rng.choice((-7, 0, 4, radius // 2))
            group = Group(side, slots, None if pivot == 0 else (1, pivot), shift)
            previous = {group.direction(0, 2): (rng.randint(-12, 10),)}
            accounts = [(cell, F(rng.randint(1, 9), 8))
                        for cell, _, _ in refine(group, radius, box, previous)]
            groups.append((group, accounts))

        cuts, marginal = common_cuts(prior, groups, 16, stats)
        weights, representatives, parts = Counter(), {}, []
        pre = sum(density * mass(prior, box) for _, boxes in groups for box, density in boxes)
        for group, accounts in groups:
            for old, density in accounts:
                for cell, signature, menu in refine(group, radius, old, cuts):
                    key = group.side, group.goods, signature
                    representatives.setdefault(key, Representative(*key, menu))
                    weights[key] += density * mass(prior, cell)
                    parts.append((group, cell, key, density))
        units, unit = quantize(list(weights.values()), rounding)
        rows = [(representatives[key], a) for key, a in zip(weights, units, strict=True)]
        post = sum(weights.values())
        lost = post - sum(units) * unit
        assert 0 <= lost <= rounding * post <= rounding * pre
        price = sampled_price(rows, cuts, goods, rng, 40, fee, stats)
        upper, _, unsafe = price_certificate(rows, cuts, price)
        assert unsafe * unit <= 3 * sum(marginal.values()) / 16
        comparisons = band_comparisons(cuts, price)
        for rep, _ in rows:
            predicted = certified_winners(rep, comparisons)
            if predicted is not None:
                assert predicted == winner_set(rep.side, rep.menu, price)
                stats['safe_representatives'] += 1

        winner_cuts = {}
        for side, v, u in cuts:
            threshold = side * (price[v] - (0 if u < 0 else price[u]))
            winner_cuts[side, v, u] = (threshold, threshold + 1)
        survivors = []
        for group, cell, key, density in parts:
            for piece, _, menu in refine(group, radius, cell, winner_cuts):
                survivors.append((group.side, menu, density * mass(prior, piece)))
        current = sum(w for _, _, w in survivors)
        assert 0 <= current <= post <= pre
        stats['quantile_discards'] += post < pre
        stats['winner_discards'] += current < post
        for label in product((-1, 1), repeat=goods):
            gain = sum(w * menu_gain(side, menu, price, label) for side, menu, w in survivors)
            assert gain <= upper * unit + lost + post - current
            eta, actual_fee = F(1, 8), fee + rounding
            assert current + eta * (gain - actual_fee * current) <= pre
            stats['settlements'] += 1
        stats['band_markets'] += 1
    assert stats['quantile_discards'] and stats['winner_discards']
    return dict(stats)


def check_real_labels(rng):
    stats = Counter()
    for side in (-1, 1):
        oracle = ray(side, 3, 4)
        oracle.zero()
        menus = [(h, tuple(zip(slots, bids, strict=True)))
                 for h in (-1, 1) for slots in ((0, 0), (0, 1), (1, 1))
                 for bids in product((1, 2), repeat=2)]
        weights = [F(rng.randrange(1, 14), 8) for _ in menus]
        for _ in range(6):
            counts, unit = quantize(weights, F(1, 32))
            rows = [(Representative(h, (), (), m), a)
                    for (h, m), a in zip(menus, counts, strict=True)]
            price = sampled_price(rows, None, 2, rng, 44, F(1, 16), stats)
            total = sum(weights)
            charged_fee = F(1, 16) + F(1, 32)
            for label in product((-1, 1), repeat=2):
                assert sum(w * menu_gain(h, menu, price, label)
                           for w, (h, menu) in zip(weights, menus, strict=True)) <= charged_fee * total
                stats['checked_feedbacks'] += 1
            reply = oracle.quote(price).labels
            weights = [w * (1 + F(1, 8) * (menu_gain(h, menu, price, reply) - charged_fee))
                       for (h, menu), w in zip(menus, weights, strict=True)]
            assert min(weights) > 0 and sum(weights) <= total
            stats['actual_LP_queries'] += 1
        stats['cold_restarts'] += len(oracle.failures)
    assert stats['cold_restarts'] == 2
    return dict(stats)


def schedule(slots, calibration, *, narrow):
    rates = certified_trees()
    slack = F(1, 10**6)
    power = {k: max(k + 1, 6 if narrow else 5 + ceil(F(k + 1, 2))) for k in slots}
    tail = tuple(F(1) for _ in slots[1:])
    first = rates[slots[0]] * (1 - sum(q / rates[k] for k, q in zip(slots[1:], tail, strict=True)))
    quotas = (F(floor(UNIT * first) + 1, UNIT), *tail)
    credit = sum(q / rates[k] for k, q in zip(slots, quotas, strict=True))
    assert credit > 1
    prefix = F(4)
    total = F(89, 4)
    rows = []
    for k, q in zip(slots, quotas, strict=True):
        count = ceil((k + 2) * q / slack)
        exponent = F(power[k]) + slack
        local = max(k + 1 + k * q / count, 6 + 2 * q / count)
        if not narrow:
            half = ceil(F(k + 1, 2))
            local = max(local, 5 + half + half * q / count)
        assert local <= exponent < F(81, 4)
        prefix += q
        total = max(total, 2 + prefix + exponent)
        rows.append({'slots': k, 'market': decimal9(exponent), 'blocks': count})
    total = max(total, 2 + prefix + calibration)
    return {'rows': rows, 'time': decimal9(total), 'prices_per_epoch': decimal9(prefix),
            'credit': str(credit), 'worst_actual_price': '20.25'}


def checks():
    rng = Random(28031)
    return {'cuts': check_cuts(rng), 'marginals': check_marginal_counterexample(),
            'shared_bands': check_bands(rng),
            'real_labels': check_real_labels(rng), 'schedules': {
                'exact_geometry_calibration8': schedule((7, 5), 8, narrow=False),
                'fingerprints_calibration8': schedule((7,), 8, narrow=True),
                'fingerprints_calibration7': schedule((7, 6), 7, narrow=True),
                'fingerprints_six_slots_calibration8': schedule((6,), 8, narrow=True),
                'fingerprints_six_slots_calibration7': schedule((6,), 7, narrow=True)}}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True, indent=2))
