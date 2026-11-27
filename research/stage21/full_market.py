"""Exact checkpoint recursion with all ordered experts in every block.

The two-coordinate tests shorten depth and branching to exercise every call.
The theorem's asymptotic parameters are checked separately. All label calls
use a real homogeneous LP and the Stage 16/17 short-chart calibration.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage16.check_basis import box_maxima
from research.stage17.real_trace import RecodedRayCalibration
from research.stage21.check_block_cost import PARAMS


def maximum_profiles(n, guesses, arity):
    """Group ordered tuples with replacement by their per-coordinate maxima."""
    states = Counter({(None,) * n: 1})
    for _ in range(arity):
        extended = Counter()
        for bids, count in states.items():
            for i, b in product(range(n), guesses):
                updated = list(bids)
                updated[i] = b if bids[i] is None else max(bids[i], b)
                extended[tuple(updated)] += count
        states = extended
    assert sum(states.values()) == (n * len(guesses)) ** arity
    return states


@dataclass(frozen=True)
class Expert:
    side: int
    bids: tuple
    pivot: tuple | None
    count: int

    def menu(self, history):
        threshold = 0
        if self.pivot is not None:
            level, index, guess = self.pivot
            if level >= len(history):
                return ()
            threshold = guess - self.side * history[level][index]
        return tuple((i, b-threshold) for i, b in enumerate(self.bids) if b is not None)


def experts(n, radius, depth, arity=4):
    guesses = range(-radius, radius+1)
    profiles = maximum_profiles(n, guesses, arity)
    pivots = [None, *product(range(depth), range(n), guesses)]
    return [Expert(h, bids, pivot, count) for (bids, count), h, pivot
            in product(profiles.items(), (-1, 1), pivots)]


def best_price(pool, weights, history, n):
    menus = [(e.side, e.menu(history)) for e in pool]
    common = max(w.denominator for w in weights)
    aggregated = Counter()
    for menu, w in zip(menus, weights):
        assert common % w.denominator == 0
        if menu[1]:
            aggregated[menu] += w.numerator * (common // w.denominator)
    bound = max(abs(b) for _, bids in aggregated for _, b in bids)

    def key(p):
        energy = sum(mass * max(0, *(b-h*p[i] for i, b in bids))
                     for (h, bids), mass in aggregated.items())
        return energy, p

    # Integer difference hyperplanes and the outside option give an integer
    # minimizer in the clipped box. Enumerate it independently for this test.
    return min(product(range(-bound, bound+1), repeat=n), key=key), menus


def menu_gain(h, menu, price, feedback):
    active = [(b-h*price[i], h*feedback[i]) for i, b in menu] + [(0, 0)]
    best = max(v for v, _ in active)
    return min(g for v, g in active if v == best)


def median(points):
    assert len(points) % 2 == 1
    return tuple(sorted(col)[len(col)//2] for col in zip(*points))


def weighted_leaf(points, boosts):
    total = prod(boosts)
    result = []
    for col in zip(*points, strict=True):
        entries = sorted(zip(col, boosts, strict=True))
        cumulative = F(1)
        for price, boost in entries:
            cumulative *= boost
            if cumulative**2 >= total:
                result.append(price)
                break
        assert prod(w for p, w in entries if p <= price)**2 >= total
        assert prod(w for p, w in entries if p >= price)**2 >= total
    return tuple(result)


class CheckpointTree:
    def __init__(self, sign, depth, schedule, long_fan, inner_fan, fee=F(0)):
        self.n, self.depth, self.starts = 2, depth, set(schedule)
        self.long_fans = (long_fan,) * depth if isinstance(long_fan, int) else tuple(long_fan)
        assert len(self.long_fans) == depth and all(fan > 0 and fan % 2 for fan in self.long_fans)
        self.inner_fan = inner_fan
        self.fee = fee
        small = sign*F(1, 2)
        self.calibration = RecodedRayCalibration([[1, small]], [[-small, 1]])
        self.types = [schedule[max(start for start in schedule if start <= j)]
                      for j in range(depth)]
        self.boosts = [PARAMS[k].root_boost**2 for k in self.types]
        self.pools = {k: experts(self.n, 2, depth, k) for k in set(self.types)}
        self.units = {k: [F(e.count) for e in pool] for k, pool in self.pools.items()}
        self.counts, self.quotes = Counter(), set()

    def label(self, price):
        chart, _, _, _ = self.calibration.terminal_chart(price)
        # With H=1, y_T is the actual coefficient vector. The Stage 16 short
        # label program tests the nonnegative coordinates in the positive block.
        maxima = box_maxima(chart, -self.calibration.eps, F(2))
        self.counts["actual label calls"] += 1
        return tuple(1 if maxima[i] >= F(1, 4) else -1 for i in range(self.n))

    def run_node(self, path, funds, block_root):
        level = len(path)
        if level == self.depth:
            return weighted_leaf(path, self.boosts), funds
        k = self.types[level]
        pars = PARAMS[k]
        if block_root:
            self.counts["unit starts"] += 1
            assert funds == self.units[k]
        entry = sum(funds)
        outputs = []
        for _ in range(self.long_fans[level] if block_root else self.inner_fan):
            quote, menus = best_price(self.pools[k], funds, path, self.n)
            self.quotes.add(quote)
            child_path = (*path, quote)
            sent = [pars.c*w for w in funds]
            if len(child_path) in self.starts:
                new_unit = self.units[self.types[len(child_path)]]
                result, independent_return = self.run_node(child_path, new_unit, True)
                assert sum(independent_return) <= sum(new_unit)
                returned = sent
                self.counts["detached transfers"] += 1
                self.counts["nonzero inherited prices"] += any(any(p) for p in child_path)
            else:
                result, returned = self.run_node(child_path, sent, False)
            labels = self.label(result)
            feedback = tuple((x > y)-(x < y) if x != y else z
                             for x, y, z in zip(result, quote, labels))
            gains = [menu_gain(h, opts, quote, feedback) for h, opts in menus]
            assert sum(w*g for w, g in zip(funds, gains)) <= 0
            funds = [(1-pars.c)*w*(1+pars.eta*(g-self.fee))+v
                     for w, g, v in zip(funds, gains, returned)]
            assert min(funds) > 0 and sum(funds) <= entry
            outputs.append(result)
        return median(outputs), funds

    def run(self):
        result, _ = self.run_node((), self.units[self.types[0]], True)
        self.counts["distinct proposals"] = len(self.quotes)
        for k, unit in self.units.items():
            count = 2*(self.n*5)**k * (1 + self.depth*self.n*5)
            assert sum(unit) == count
            self.counts[f"experts at arity {k}"] = count
        return result, self.counts


def check():
    assert weighted_leaf(((0,), (1,), (2,)), (F(4), F(4), F(25))) == (2,)
    assert weighted_leaf(((1,), (1,), (3,), (4,)), (F(4),)*4) == (1,)
    b3, b5 = PARAMS[3].root_boost**2, PARAMS[5].root_boost**2
    ordered = ((0,), (1,), (2,), (3,))
    assert weighted_leaf(ordered, (b3, b3, b5, b5)) == (2,)
    assert weighted_leaf(ordered, (b5, b5, b3, b3)) == (1,)
    # The full multiplicities are independent of any tree or calibration.
    profile = maximum_profiles(2, range(-2, 3), 4)
    raw = Counter()
    for options in product(product(range(2), range(-2, 3)), repeat=4):
        raw[tuple(max((v for j, v in options if i == j), default=None) for i in range(2))] += 1
    assert profile == raw
    reports = []
    for sign in (-1, 1):
        for schedule, fee in (({0:4, 1:4}, F(0)), ({0:4, 2:4}, F(0)),
                              ({0:5, 1:3}, F(1, 2**60)), ({0:3, 2:5}, F(1, 2**60))):
            search = CheckpointTree(sign, 3, schedule, long_fan=3, inner_fan=1, fee=fee)
            result, counts = search.run()
            assert counts["unit starts"] == 4 and counts["detached transfers"] == 3
            reports.append((sign, schedule, result, dict(counts)))
        schedule = dict(enumerate((5, 5, 4, 4, 3, 3)))
        search = CheckpointTree(sign, 6, schedule, long_fan=(3, 1, 1, 1, 1, 3),
                                inner_fan=1, fee=F(1, 2**60))
        result, counts = search.run()
        assert counts["unit starts"] == 16 and counts["detached transfers"] == 15
        assert counts["actual label calls"] == 24 and counts["nonzero inherited prices"] > 0
        reports.append((sign, schedule, result, dict(counts)))
    return reports


if __name__ == "__main__":
    for experiment in check():
        print(experiment)
