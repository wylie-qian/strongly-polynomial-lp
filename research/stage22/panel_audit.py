"""Exact feedback, unit-shadow and binary-panel audit on two homogeneous LPs."""

from bisect import bisect_right
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage16.check_basis import box_maxima
from research.stage17.real_trace import RecodedRayCalibration
from research.stage21.full_market import best_price, median, menu_gain


@dataclass(frozen=True)
class Bidder:
    side: int
    slots: tuple
    pivot: tuple | None
    point: tuple
    count: int

    def offsets(self, history, price):
        if self.pivot is not None:
            level, coordinate = self.pivot
            if level >= len(history):
                return ()
            base = self.side * history[level][coordinate]
        else:
            base = 0
        return (0, *(base-self.side*price[i] for i in self.slots))

    def menu(self, history):
        offsets = self.offsets(history, (0, 0))
        return tuple((i, x+y) for i, x, y in zip(self.slots, self.point[1:], offsets[1:]))


def pool_with_groups():
    bidders, groups = [], []
    for side, slots, pivot in product((-1, 1), product(range(2), repeat=2),
                                      [None, *product(range(3), range(2))]):
        # Count the common translations of a bid tuple and its pivot guess.
        points = Counter((0, a-offset, b-offset) for a, b in product(range(-1, 2), repeat=2)
                         for offset in ((0,) if pivot is None else range(-1, 2)))
        start = len(bidders)
        bidders.extend(Bidder(side, slots, pivot, x, n) for x, n in points.items())
        groups.append(range(start, len(bidders)))
    assert sum(e.count for e in bidders) == 2*6**2*(1+3*6)
    return bidders, groups


def separators(cuts, allowed):
    chosen, unseen = [], 0
    for position, multiplicity in sorted(cuts.items()):
        if unseen+multiplicity > allowed:
            chosen.append(position)
            unseen = 0
        else:
            unseen += multiplicity
    return chosen


@dataclass
class Panel:
    size: int
    cuts: list
    true: list
    low: list
    error_factor: Q


def down(x, bits=8):
    """Round the positive value downward to a binary significand."""
    power = x.numerator.bit_length()-x.denominator.bit_length()
    if x < Q(2)**power:
        power -= 1
    step = Q(2)**(power-bits+1)
    ans = (x//step)*step
    assert x >= ans >= (1-Q(1, 2**(bits-1)))*x > 0
    return ans


def run(sign, root_fan=9, float_accounts=False, lagged=False, abort_after=None,
        price_selector=best_price, price_error=Q(0)):
    bidders, groups = pool_with_groups()
    pairs = tuple(combinations(range(3), 2))
    c, eta, fee = Q(1, 8), Q(1, 4), Q(1, 1024)
    coeff = lambda g: (1-c)*(1+eta*(g-fee))
    gain_ratio = coeff(1)/coeff(-1)
    calibration = RecodedRayCalibration([[1, sign*Q(1, 2)]], [[-sign*Q(1, 2), 1]])
    counts, quotes = Counter(), set()
    units = [Q(1)]*len(bidders)
    blank_cuts = lambda: [[Counter() for _ in pairs] for _ in groups]
    if lagged:
        from research.stage22.lagged_panels import LaggedReplay
        scheduler = LaggedReplay(bidders, groups, pairs, units, c, eta, fee, frames_per_probe=7)
    else:
        scheduler = None
    # The local probe has seven settlements and depth three. This loose bound
    # covers each chronological multiplication and its two rounded summands.
    beta = (1-Q(1, 2**18))**100 if float_accounts else Q(1)
    assert 1-beta < fee

    def money(value):
        return down(value, 19) if float_accounts else value

    class InterruptedProbe(Exception):
        pass

    def quote(history, actual, shadow, lower_actual, lower_shadow, cuts):
        weighted = [w*e.count for w, e in zip(actual, bidders)]
        offered = [money(w*e.count) for w,e in zip(lower_actual,bidders)]
        assert all(beta*w <= a <= w for a,w in zip(offered,weighted))
        price, menus = price_selector(bidders, offered, history, 2)
        quotes.add(price)
        path = (*history, price)
        sent = [c*w for w in actual]
        shadow_sent = [c*w for w in shadow]
        lower_sent = [money(c*w) for w in lower_actual]
        lower_shadow_sent = [money(c*w) for w in lower_shadow]
        if scheduler:
            scheduler.split()
        if len(path) == 3:
            returned_price = median(path)
        else:
            child_prices = []
            for _ in range(3 if len(path) == 1 else 1):
                returned_price, sent, shadow_sent, lower_sent, lower_shadow_sent = quote(
                    path, sent, shadow_sent, lower_sent, lower_shadow_sent, cuts)
                child_prices.append(returned_price)
            returned_price = median(child_prices)
        if abort_after is not None and counts['physical_quotes'] == abort_after:
            raise InterruptedProbe
        chart, _, _, _ = calibration.terminal_chart(returned_price)
        maxima = box_maxima(chart, -calibration.eps, Q(2))
        feedback = tuple((a>b)-(a<b) if a != b else (1 if z>=Q(1, 4) else -1)
                         for a, b, z in zip(returned_price, price, maxima))
        gains = [menu_gain(h, opts, price, feedback) for h, opts in menus]
        if scheduler:
            scheduler.settle(gains)
        assert sum(w*g for w, g in zip(offered, gains)) <= price_error*sum(offered)
        assert sum(w*g for w, g in zip(weighted, gains)) <= fee*sum(weighted)
        for gid, group in enumerate(groups):
            offsets = bidders[group.start].offsets(history, price)
            if offsets:
                for d, (a, b) in enumerate(pairs):
                    mid = 2*(offsets[b]-offsets[a])
                    cuts[gid][d].update((mid-1, mid+1))
        counts['physical_quotes'] += 1
        actual_return = [coeff(g)*w+v for g,w,v in zip(gains,actual,sent)]
        shadow_return = [coeff(g)*w+v for g,w,v in zip(gains,shadow,shadow_sent)]
        lower_return = [money(money(coeff(g)*w)+v) for g,w,v in zip(gains,lower_actual,lower_sent)]
        lower_unit = [money(money(coeff(g)*w)+v) for g,w,v in zip(gains,lower_shadow,lower_shadow_sent)]
        assert all(beta*w <= a <= w for w,a in zip(actual_return,lower_return))
        assert all(beta*w <= a <= w for w,a in zip(shadow_return,lower_unit))
        counts['strict_float_debits'] += sum(a<w for a,w in zip(lower_return,actual_return))
        return returned_price, actual_return, shadow_return, lower_return, lower_unit

    def compress(size, cuts, exact, old, inherited):
        # A large allowance here intentionally creates nonconstant test cells.
        allowed = 3*size
        low = list(old)
        for gid, group in enumerate(groups):
            barriers = [separators(d, allowed) for d in cuts[gid]]
            cells = defaultdict(list)
            for j in group:
                pt = bidders[j].point
                key = tuple(bisect_right(split, 2*(pt[a]-pt[b]))
                            for (a,b), split in zip(pairs, barriers))
                cells[key].append(j)
            for members in cells.values():
                hi, lo = max(exact[j] for j in members), min(exact[j] for j in members)
                assert hi <= lo*gain_ratio**(len(pairs)*allowed)
                base = min(old[j] for j in members)
                quantized = down(base)
                counts['nonconstant_cells'] += (hi != lo)
                counts['strict_spatial_debits'] += sum(old[j] > base for j in members)
                for j in members:
                    low[j] = quantized
        error = inherited*gain_ratio**(len(pairs)*allowed)*Q(128,127)
        assert all(0 < a <= b <= d <= error*a for a,b,d in zip(low,old,exact))
        return Panel(size, cuts, exact, low, error)

    panels, funds, true_product = [], units, units
    for index in range(1,root_fan+1):
        if scheduler:
            scheduler.begin(index)
        cuts = blank_cuts()
        try:
            _, returned, factor, _, lower_factor = quote((), funds, units, funds, units, cuts)
        except InterruptedProbe:
            assert scheduler is not None
            counts.update(scheduler.counts)
            counts['injected_interrupted_request'] = 1
            counts['unreplayed_frames_at_interrupt'] = len(scheduler.frames)
            return dict(counts)
        assert returned == [w*v for w,v in zip(funds,factor)]
        counts['unit_shadow_checks'] += len(bidders)
        true_product = [w*v for w,v in zip(true_product,factor)]
        raw_cuts = cuts
        new = compress(1, cuts, factor, lower_factor, 1/beta)
        while panels and panels[-1].size == new.size:
            left = panels.pop()
            cuts = [[a+b for a,b in zip(ca,cb)] for ca,cb in zip(left.cuts,new.cuts)]
            new = compress(left.size+new.size, cuts,
                           [a*b for a,b in zip(left.true,new.true)],
                           [a*b for a,b in zip(left.low,new.low)], left.error_factor*new.error_factor)
            counts['binary_merges'] += 1
        panels.append(new)
        canonical = [prod(p.low[j] for p in panels) for j in range(len(units))]
        funds = scheduler.finish(returned, factor, lower_factor, raw_cuts, canonical) if scheduler else canonical
        error = prod(p.error_factor for p in panels)
        assert all(w <= v and w <= ideal <= w*error for w,v,ideal in zip(funds,returned,true_product))
        assert sum(w*e.count for w,e in zip(funds,bidders)) <= sum(e.count for e in bidders)
    counts['distinct_prices'] = len(quotes)
    if scheduler:
        counts.update(scheduler.counts)
    assert counts['nonconstant_cells'] and counts['strict_spatial_debits']
    return dict(counts)


if __name__ == '__main__':
    for side in (-1,1):
        for float_accounts in (False,True):
            print(side, float_accounts, run(side, float_accounts=float_accounts))
