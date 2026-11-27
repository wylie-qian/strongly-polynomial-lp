"""Small finite model of the product packets, cash burns and real LP quotes."""

from bisect import bisect_left
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage16.check_basis import box_maxima
from research.stage17.real_trace import RecodedRayCalibration
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import menu_gain


class ScalarTree:
    def __init__(self, bits):
        self.bits = bits
        self.low = -(1 << (bits - 1))
        self.high = -self.low - 1
        self.leaves = [(self.low, self.high)]

    def insert(self, x):
        if x < self.low or x > self.high:
            return
        for i, (a, b) in enumerate(self.leaves):
            if a <= x <= b:
                break
        parts = []
        while a < b:
            m = (a + b)//2
            if x <= m:
                parts.append((m+1, b))
                b = m
            else:
                parts.append((a, m))
                a = m+1
        self.leaves[i:i+1] = sorted([*parts, (x, x)])

    def snapshot(self):
        return {x: F(1, len(self.leaves)*(b-a+1)) for a, b in self.leaves
                for x in range(a, b+1)}


def bins(cuts, v):
    pos = bisect_left(cuts, v)
    return 2*pos + int(pos < len(cuts) and cuts[pos] == v)


def signature(profile, cuts):
    return tuple(bins(axis, v) for axis, v in zip(cuts, profile, strict=True))


def quantiles(counts, K):
    mass = sum(counts.values())
    if not mass:
        return []
    # Isolate every crossing atom, including heavy atoms. Each remaining
    # open interval has mass at most mass/K in the original marginal.
    result, running, rank = [], F(0), 1
    for x, weight in sorted(counts.items()):
        running += weight
        while rank <= K and rank*mass <= K*running:
            if not result or result[-1] != x:
                result.append(x)
            rank += 1
    return result


class Group:
    def __init__(self, h, pivot, prior):
        self.side, self.pivot = h, pivot
        self.cuts = [[], [], []]
        self.funds = {v: prod(prior[x] for x in v) for v in product(prior, repeat=3)}
        guesses = range(-1, 2)
        offsets = guesses if pivot else (0,)
        self.physical = sorted({(a-b, c-b, a-c)
                                for a, c, b in product(guesses, guesses, offsets)})
        self.reference = {v: self.funds[v] for v in self.physical}

    def refine(self, cuts):
        self.cuts = [sorted(set(a).union(b)) for a, b in zip(self.cuts, cuts, strict=True)]
        reps = {signature(v, self.cuts): v for v in self.physical}
        self.funds = {v: w for v, w in self.funds.items() if signature(v, self.cuts) in reps}
        assert all(v in self.funds for v in self.physical)
        return reps

    def quote_grid(self, K, tree):
        marginals = [Counter() for _ in self.cuts]
        for v, w in self.funds.items():
            for axis, x in zip(marginals, v, strict=True):
                axis[x] += w
        cuts = [quantiles(m, K) for m in marginals]
        for m, axis in zip(marginals, cuts, strict=True):
            totals = Counter()
            for x, w in m.items():
                totals[bins(axis, x)] += w
            assert all(K*w <= sum(m.values()) for b, w in totals.items() if b % 2 == 0)
            for x in axis:
                tree.insert(x)
        self.refine(cuts)
        weights = Counter()
        for v, w in self.funds.items():
            weights[signature(v, cuts)] += w
        reps = {signature(v, cuts): v for v in self.physical}
        return [(reps[key], w) for key, w in weights.items()]

    def menu(self, v, offset):
        return ((0, v[0]+offset), (1, v[1]+offset))

    def comparison_grid(self, p, offset, tree):
        h = self.side
        thresholds = (h*p[0]-offset, h*p[1]-offset, h*(p[0]-p[1]))
        for v in thresholds:
            tree.insert(v)
        return self.refine([[v] for v in thresholds])


def trace(sign, K=16):
    tree = ScalarTree(3)
    slope = sign*F(1, 8)
    calibration = RecodedRayCalibration([[F(1), slope]], [[-slope, F(1)]])
    def ask(p):
        chart, _, _, _ = calibration.terminal_chart(p)
        heights = box_maxima(chart, -calibration.eps, F(2))
        return tuple(1 if heights[i] >= F(1, 4) else -1 for i in range(2))

    # Initialize at the zero quote; the real re-encoder first requests a
    # restart there. No accepted observations cross that boundary.
    first = ask((0, 0))
    eta, fee, counts = F(1, 16), F(1, 2), Counter()
    records = []
    for attempt in range(4):
        frozen = tree.snapshot()
        before = list(tree.leaves)
        groups = [Group(h, pivot, frozen) for h, pivot in product((-1, 1), (False, True))]
        last = (0, 0)
        for _ in range(3):
            entry = sum(sum(g.funds.values()) for g in groups)
            offsets = [g.side*last[0] if g.pivot else 0 for g in groups]
            representatives = []
            for g, offset in zip(groups, offsets, strict=True):
                representatives.extend((g.side, w, g.menu(v, offset)) for v, w in g.quote_grid(K, tree))
            priced = sum(w for _, w, _ in representatives)
            price, _ = circulation_price(representatives, 2)
            answer = ask(price)
            cells = [g.comparison_grid(price, offset, tree) for g, offset in zip(groups, offsets, strict=True)]
            kept = sum(sum(g.funds.values()) for g in groups)
            assert kept <= priced <= entry
            counts['pricing_burns'] += priced < entry
            counts['winner_burns'] += kept < priced
            for z in product((-1, 1), repeat=2):
                proxy = sum(w*menu_gain(h, options, price, z) for h, w, options in representatives)
                gain = F(0)
                for g, cs, offset in zip(groups, cells, offsets, strict=True):
                    values = {key: menu_gain(g.side, g.menu(rep, offset), price, z) for key, rep in cs.items()}
                    gain += sum(w*values[signature(v, g.cuts)] for v, w in g.funds.items())
                assert proxy <= 0
                assert gain <= proxy + F(6, K)*entry + priced-kept
                assert kept + eta*(gain-fee*kept) <= entry
                counts['all_feedback_clearings'] += 1
            for g, cs, offset in zip(groups, cells, offsets, strict=True):
                factors = {key: 1 + eta*(menu_gain(g.side, g.menu(rep, offset), price, answer)-fee)
                           for key, rep in cs.items()}
                for v in g.funds:
                    g.funds[v] *= factors[signature(v, g.cuts)]
                for v in g.physical:
                    g.reference[v] *= 1 + eta*(menu_gain(g.side, g.menu(v, offset), price, answer)-fee)
                    assert g.funds[v] == g.reference[v]
                    counts['physical_accounts_checked'] += 1
            records.append((price, answer))
            last = price
        # Detect this retrospective audit event on actual difference values.
        # The algorithm itself only sees prices, its dictionary and the LP.
        unchanged = set(before).intersection(tree.leaves)
        for g in groups:
            for true in g.physical:
                box = [next(ab for ab in before if ab[0] <= x <= ab[1]) for x in true]
                if not all(ab in unchanged for ab in box):
                    continue
                keys = tuple(product(*(range(a,b+1) for a,b in box)))
                mass = sum(g.funds[v] for v in keys)
                multiplier = g.reference[true]/prod(frozen[x] for x in true)
                assert mass == multiplier / len(before)**3
                counts['uncut_packets_checked'] += 1
        assert abs(sum(frozen.values())-1) == 0
    assert counts['pricing_burns'] and counts['uncut_packets_checked']
    return {"sign": sign, "K": K, "cold_feedback": first, "restarts": calibration.restarts,
            "complete_quotes_including_zero": len(records)+1, "distinct_prices": len({p for p,z in records}),
            "distinct_feedback": len({first, *(z for p,z in records)}), "final_leaves": len(tree.leaves),
            **counts}


if __name__ == "__main__":
    coarse = trace(1, 2)
    assert coarse["winner_burns"] > 0
    print(json.dumps([trace(-1), trace(1), coarse], sort_keys=True))
