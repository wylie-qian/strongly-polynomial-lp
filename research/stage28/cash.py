"""Rational cash predicates and finite, uniformly initialized seven-slot runs."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import ceil, comb, floor
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.full_market import median, menu_gain
from research.stage25.charge import FEE, TREES, certify, log_bounds
from research.stage25.market import market_energy, scaled_price
from research.stage26.tree import EXPONENT, FANOUT, SIGMA, TAIL, transfer_parameters
from research.stage27.cash import extended_dormant_floors
from research.stage27.decoder import ModularMotherChart, check_chart, exact_labels, pow2
from research.stage27.rates import certified_trees, schedule


P = TREES[7]
ACTUAL_FEE = FEE / 2
LAM, Z, V, RESERVE, C, C0, CP = transfer_parameters()
K_IDLE = P.c / (1 - P.c)
K_ACTIVE = K_IDLE / (1 + P.eta)
HIGH_MASS = {7: Q('.002848'), 8: Q('.001034')}


def count_bound(n, terms, kappa, mass):
    return mass**n * sum(comb(n, t) * Q(n - t, n)**(n - t)
                         * Q(t, n)**t / kappa**t for t in range(terms + 1))


def verify_high_mass():
    """Bounds for all parent distributions, with at most one partial atom."""
    threshold, mass = C0 / C, P.delta * V
    assert Q(1, LAM) < threshold < 1
    kappa1 = (LAM - 1 / threshold) / (LAM - 1)
    kappa2, kappa3, kappa4 = map(Q, ('.714', '.832', '.882'))
    for j, kappa in ((2, kappa2), (3, kappa3), (4, kappa4)):
        assert (1 / (LAM - (LAM - 1) * kappa))**j < threshold
    for n in (7, 8):
        b = (1 - kappa1) * mass / (kappa1 * (n - kappa1))
        a = mass - kappa1 * b
        candidates = (mass**n, a**n + n*a**(n - 1)*b,
                      count_bound(n, 2, kappa2, mass), count_bound(n, 3, kappa3, mass),
                      (mass / kappa4)**n)
        assert 0 < b < mass / kappa1 and 0 < kappa1 < 1
        assert candidates[1] == max(candidates) < HIGH_MASS[n]
    return {str(n): str(v) for n, v in HIGH_MASS.items()}


def cash_exposure(current, future):
    """Uniform bound on high-class cash, divided by the failure width."""
    return (HIGH_MASS[7] * current
            + HIGH_MASS[8] * RESERVE * sum(P.decay**j * a for j, a in enumerate(future)))


def certified_charge(probes, sigma, exposure):
    return max(sigma * probes / C,
               sigma * probes / C0 - (1 / C0 - 1 / C) * exposure)


def price_debt():
    epsilon, _, mass, *_ = certify(P)
    return epsilon - log_bounds(1 - P.eta)[0] + mass * FEE


def least_probe_credit(bounds):
    """Minimum over all sets of at least half the probes, counting negatives."""
    needed = (sum(bounds.values()) + 1) // 2
    credit = Q(0)
    for bound, count in sorted(bounds.items()):
        take = count if bound < 0 else min(count, max(0, needed))
        credit += take * bound
        needed -= take
    return credit


def verify_node_credit():
    values = tuple(map(Q, ('-.03', '0', '.001', '.004', '-.01', '.003', '.02')))
    for size in (1, 3, 5, 7):
        bounds = values[:size]
        brute = min(sum(bound for bound, selected in zip(bounds, chosen, strict=True) if selected)
                    for chosen in product((False, True), repeat=size) if 2 * sum(chosen) >= size)
        assert least_probe_credit(Counter(bounds)) == brute


def verify_tiers():
    eps, old_sigma, mass, *_ = certify(P)
    due = price_debt()
    base = eps / 2 + mass * (log_bounds(1 - P.c)[0] - FEE)
    rates = certified_trees()
    rows = []
    for theta, fan in ((TAIL, FANOUT), (Q(4, 5), 291161), (Q(9, 10), 342311), (Q(1), 425123)):
        floors = P.dormant_floors if theta == TAIL else extended_dormant_floors(P)
        rebates = [K_IDLE * f / (1 + K_IDLE * f) for f in floors]
        dormant = RESERVE * (sum(P.decay**j * h for j, h in enumerate(rebates[:-1]))
                             + P.decay**(len(rebates) - 1) * rebates[-1] / (1 - P.decay))
        offset = log_bounds(K_ACTIVE)[0] + (mass - 1) * log_bounds(K_IDLE)[0] - dormant
        regular = base + P.decay * dormant
        limit = min(regular + offset / fan, base + offset / P.boundary_fanout)
        coeff = 1 / (theta / C + (1 - theta) / C0)
        needed = coeff * due / fan
        sigma = SIGMA if theta == TAIL else (needed + limit) / 2
        assert fan % 2 and fan <= P.boundary_fanout and offset < 0
        assert needed < sigma < limit and (theta != TAIL or sigma < old_sigma)
        assert certified_charge(fan, sigma, theta * sigma * fan) > due
        if theta < 1:
            log_increase = log_bounds(1 + P.eta)[1]
            high_terminal = HIGH_MASS[7] * (fan * log_increase + K_IDLE)
            high_terminal += HIGH_MASS[8] * (mass - 1) * K_IDLE
            assert certified_charge(fan, sigma, high_terminal) > due
            assert certified_charge(fan, sigma, 10 * sigma * fan) < due
        if theta == TAIL:
            worst_probe = eps - due
            assert regular * fan + offset + least_probe_credit(
                Counter({worst_probe: 10, eps: fan - 10})) > sigma * fan
        tree_rate = Q(ceil(10**9 * log_bounds(fan)[1]
                           / log_bounds(P.boost_root / Z)[0]), 10**9)
        assert theta != 1 or tree_rate == rates[7]
        ars = {**rates, 7: EXPONENT if theta == TAIL else tree_rate}
        mixed = schedule('mixed', (7, 6), ars)
        bits = schedule('market_bits', (7, 6, 5, 4), ars)
        result = {'tail_fraction_sufficient': str(theta), 'seven_fanout': fan,
                  'mixed': mixed['total'], 'market_bits': bits['total'],
                  'single_quote': mixed['including_restart_per_quote']}
        if theta < 1:
            exposure = (sigma * fan / C0 - due) / (1 / C0 - 1 / C)
            display_budget = Q(floor(10**7 * exposure), 10**7)
            assert theta != TAIL or Q('280.5447') < display_budget
            result['safe_edge_exposure_at_min_fanout'] = float(display_budget)
        rows.append(result)
    assert [(a['mixed'], a['market_bits']) for a in rows] == [
        ('43.426726767', '43.765994766'), ('43.655830091', '43.981713521'),
        ('44.024443184', '44.328791672'), ('44.517903778', '44.793423541')]
    return rows


@lru_cache(maxsize=None)
def profiles(pivoted):
    """Multiplicity of each maximum profile in all ordered seven-slot groups."""
    bids = range(-1, 2)
    if pivoted:
        vectors = {tuple(a - b for a in line)
                   for line in product(bids, repeat=7) for b in bids}
    else:
        vectors = tuple(product(bids, repeat=7))
    raw = Counter()
    for n in range(8):
        for line in vectors:
            key = (max(line[:n], default=None), max(line[n:], default=None))
            raw[key] += comb(7, n)
    assert sum(raw.values()) == 2**7 * len(vectors)
    return raw


class UniformMarket:
    """Two goods, singleton common bands, all ordered slots and all pivot groups."""

    def __init__(self, rhs, fanout):
        self.rhs, self.fanout = rhs, fanout
        self.descriptions = (None, *product(range(len(fanout)), range(2)))
        self.chart = ModularMotherChart(((Q(1), Q(rhs)),), (0,))
        assert not self.chart.learned
        self.counts = Counter()
        self.seen = set()
        self.peak_exposure = Q(0)

    def opening(self):
        # Each nominal group has 5^28 virtual atoms and exactly one unit of
        # cash. Each retained physical atom initially has the same 5^-28 share.
        # Inactive virtual atoms never affect a price, so store point factors.
        return {(h, p, b): Q(1) for h, p in product((-1, 1), self.descriptions)
                for b in profiles(p is not None)}

    def quote(self, path, funds):
        aggregate, menus = Counter(), {}
        for (side, pivot, bids), amount in funds.items():
            if pivot is not None and pivot[0] >= len(path):
                continue
            offset = 0 if pivot is None else side * path[pivot[0]][pivot[1]]
            menu = tuple((i, b + offset) for i, b in enumerate(bids) if b is not None)
            menus[side, pivot, bids] = menu
            aggregate[side, menu] += profiles(pivot is not None)[bids] * amount
        total = sum(aggregate.values())
        capacity = 2**66 * len(aggregate)
        quoted = [(h, floor(amount * capacity / total), menu)
                  for (h, menu), amount in aggregate.items()]
        price, optimum, _ = scaled_price(quoted, 2, audit=True)
        bound = max(abs(b) for _, _, menu in quoted for _, b in menu)
        box = product(range(-bound, bound + 1), repeat=2)
        assert optimum == min(market_energy(quoted, x) for x in box)
        self.counts['cleared_quotes'] += 1
        self.seen.add(price)
        return price, menus

    def feedback(self, price, returned):
        reply = self.chart.reply(returned)
        check_chart(self.chart, reply, [pow2(-v) for v in returned])
        labels = exact_labels(reply[0], reply[2], self.chart.eps)
        maximum = max(1 - self.rhs * x for x in returned)
        assert all(z == self.rhs for x, z in zip(returned, labels, strict=True)
                   if 1 - self.rhs * x == maximum)
        return tuple((x > y) - (x < y) if x != y else z
                     for x, y, z in zip(returned, price, labels, strict=True))

    def conserved(self, before, after):
        # Each key includes only retained physical atoms. For dormant groups
        # that have not been refined yet, their other atoms pay zero gain.
        def retained_amount(funds):
            return sum(profiles(p is not None)[b] * m for (_, p, b), m in funds.items())

        assert retained_amount(after) <= retained_amount(before)
        assert all(m > 0 for m in after.values())
        self.counts['physical_cash_updates'] += len(after)

    def visit(self, path, funds):
        level = len(path)
        if level == len(self.fanout):
            return median(path), funds
        results = []
        for _ in range(self.fanout[level]):
            price, menus = self.quote(path, funds)
            invested = {key: P.c * w for key, w in funds.items()}
            returned, paid = self.visit((*path, price), invested)
            feedback = self.feedback(price, returned)
            final = {}
            for key, w in funds.items():
                side = key[0]
                gain = menu_gain(side, menus[key], price, feedback) if key in menus else 0
                final[key] = (1 - P.c) * w * (1 + P.eta * (gain - ACTUAL_FEE)) + paid[key]
            self.conserved(funds, final)
            if level + 1 < len(self.fanout):
                self.cash_upper(level, invested, paid)
            funds = final
            results.append(returned)
        return median(results), funds

    def cash_upper(self, level, entry, paid):
        current, future = Q(0), [Q(0) for _ in self.fanout[level + 1:]]
        for key, after in paid.items():
            pivot = key[1]
            if pivot is None or pivot[0] < level:
                continue
            # ln(1+x) <= x. The nonnegative rebates can only lower the cash.
            bonus = K_IDLE * after / entry[key]
            if pivot[0] == level:
                current = max(current, bonus)
            else:
                distance = pivot[0] - level - 1
                future[distance] = max(future[distance], bonus)
        exposure = cash_exposure(current, future)
        assert exposure > 0
        self.peak_exposure = max(self.peak_exposure, exposure)
        self.counts['observable_child_cash_checks'] += 1

    def run(self):
        root, _ = self.visit((), self.opening())
        return {'fanout': self.fanout, 'root': root, 'distinct_prices': len(self.seen),
                'observable_child_cash_peak_upper': float(self.peak_exposure),
                **dict(self.counts)}


def original_certificate(rhs, target):
    """Recover and verify the original LP 0 * x <= rhs on the reported side."""
    matrix, side = Q(0), (target > 0) - (target < 0)
    if side == 1:
        primal = Q(0)
        return 'feasible' if matrix * primal <= rhs else None
    if side == -1 and rhs:
        farkas = -Q(1) / rhs
        return 'infeasible' if farkas >= 0 and matrix * farkas == 0 and rhs * farkas < 0 else None
    return None


def check_uniform_runs():
    runs = []
    for rhs, expected in ((1, 'feasible'), (-1, 'infeasible')):
        assert original_certificate(rhs, -rhs) is None
        attempts = []
        for budget in ((1, 1, 1), (1, 15, 3)):
            result = UniformMarket(rhs, budget).run()
            result['original_certificate'] = original_certificate(rhs, result['root'][0])
            attempts.append(result)
            if result['original_certificate'] is not None:
                break
        fast, wider = attempts
        assert fast['root'] == (0, 0) and fast['original_certificate'] is None
        assert wider['root'] == (rhs, rhs) and wider['original_certificate'] == expected
        assert (fast['cleared_quotes'], wider['cleared_quotes']) == (3, 61)
        runs.append({'rhs': rhs, 'attempts': attempts})
    return runs


if __name__ == '__main__':
    verify_node_credit()
    print(json.dumps({'high_side_mass': verify_high_mass(), 'tiers': verify_tiers(),
                      'uniform_closed_loops': check_uniform_runs()}, sort_keys=True))
