"""Independent markets at selected depths of the four-slot price tree.

The explicit toy markets use the actual recursive feedback and two genuine
two-coordinate calibrations. Their small expert pool, depth and fanout test
the new accounting rules. The asymptotic claims are separately checked with
exact powers and a rational enclosure of the tree exponent.
"""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage17.real_trace import ColdCalibration, label_lp


DEPTH_SHARES = (389897, 266425, 173821, 104368, 52278, 13211)
INVEST = F(3, 65536)
ETA = F(35, 512)


def split_depths(depth):
    if depth < 1 or depth % 2 == 0:
        raise ValueError("a positive odd total depth is required")
    end = 0
    used = 0
    groups = []
    for share in DEPTH_SHARES:
        used += share
        cut = (used * depth) // 1_000_000
        if cut > end:
            groups.append(cut - end)
        end = cut
    assert sum(groups) == depth
    return groups


def count_tree(block_depths, normal, root):
    """Counts paid at every level, without constructing a large tree."""
    starts, calls, queries, work = 1, 0, 0, 0
    for levels in block_depths:
        assert levels >= 1
        paid_in_one = sum(root*normal**j for j in range(levels))
        children = root*normal**(levels-1)
        calls += starts
        queries += starts*paid_in_one
        work += starts*paid_in_one**4
        starts *= children
    return calls, queries, work


def check_budgets():
    # Both endpoints of this enclosure were proved in LPBounds.Stage17.
    lower = F(3846486284, 10**8)
    upper = F(3846486285, 10**8)
    prefix = F(0)
    costs = []
    for share in DEPTH_SHARES:
        x = 4 + upper*share/1_000_000
        costs.append(prefix+4*x)
        prefix += x
    assert sum(DEPTH_SHARES) == 1_000_000
    assert all(12+v < F(8799,100) and 16+v < F(9199,100) for v in costs)
    assert 25+prefix < F(8799,100)         # Actual calibration, both models.
    assert 15+4+prefix < F(8799,100)       # Flow on scalar capacities.
    assert 15+8+prefix < F(8799,100)       # Flow even on explicit capacities.
    # The equalized exponents attain the algebraic lower envelope for this
    # six-block cost expression. The executable schedule is rational.
    for a in (lower, upper):
        value = (a+24)/(1-F(3,4)**6)
        xs = [value*F(3,4)**i/4 for i in range(6)]
        assert min(xs) > 4 and sum(xs) == a+24
        assert all(sum(xs[:i])+4*x == value for i,x in enumerate(xs))
    for levels in range(1, 1501, 2):
        groups = split_depths(levels)
        assert all(g >= 1 for g in groups)
        assert count_tree(groups, 3, 7)[1] >= sum(groups)
    return [round(float(12+v), 8) for v in costs]


@dataclass(frozen=True)
class Expert:
    side: int
    bids: tuple
    # (global level, physical coordinate, guessed demand), or None
    pivot: tuple | None

    def active_bids(self, history):
        if self.pivot is None:
            threshold = 0
        else:
            level, coordinate, guess = self.pivot
            if level >= len(history):
                return ()
            threshold = guess-self.side*history[level][coordinate]
        return tuple((i, v-threshold) for i,v in self.bids)


def test_experts():
    bids = (
        ((0,-1),(0,0),(0,1),(0,2)),
        ((1,-1),(1,0),(1,1),(1,2)),
        ((0,1),(1,2),(0,0),(1,-1)),
        ((0,2),(1,1),(0,-1),(1,0)),
        ((0,1),(1,1),(0,0),(1,0)),
    )
    pivots = (None,(0,0,1),(0,1,1),(1,0,0),(2,1,-1))
    return tuple(Expert(h,b,t) for h,b,t in product((-1,1), bids, pivots))


def coordinate_median(history):
    assert len(history) % 2
    return tuple(sorted(column)[len(history)//2] for column in zip(*history))


def choose_price(history, experts, wealth):
    active = [e.active_bids(history) for e in experts]
    radius = max([0, *(abs(v) for row in active for _,v in row)])
    best = None
    for price in product(range(-radius, radius+1), repeat=2):
        total = F(0)
        for expert, bids, money in zip(experts, active, wealth):
            utility = max((0, *(v-expert.side*price[i] for i,v in bids)))
            total += money*utility
        key = (total, sum(map(abs,price)), price)
        if best is None or key < best:
            best = key
    return best[-1], active


def market_payoffs(price, feedback, experts, active):
    gains = []
    for expert, bids in zip(experts, active):
        options = [(0,0), *((v-expert.side*price[i], expert.side*feedback[i]) for i,v in bids)]
        winning_utility = max(u for u,_ in options)
        gains.append(min(payoff for u,payoff in options if u == winning_utility))
    return gains


class ReferenceTree:
    def __init__(self, cuts, sign):
        self.terminal = 3
        self.cuts = set(cuts)
        self.normal = 3
        self.root_fanout = 3
        self.experts = test_experts()
        self.unit = (F(1),)*len(self.experts)
        tiny = F(sign,2)
        self.cal = ColdCalibration([[1,tiny]], [[-tiny,1]], 2)
        self.stats = Counter()
        self.observed = set()

    def run_block(self, history):
        self.stats["unit accounts"] += 1
        return self.visit(history, self.unit, True)

    def visit(self, history, initial, at_root):
        if len(history) == self.terminal:
            return coordinate_median(history), initial
        wealth = initial
        prices = []
        for _ in range(self.root_fanout if at_root else self.normal):
            y, active = choose_price(history, self.experts, wealth)
            self.observed.add(y)
            borrowed = tuple(INVEST*w for w in wealth)
            extended = (*history, y)
            if len(extended) in self.cuts:
                x, separate = self.run_block(extended)
                self.stats["different external accounts"] += (separate != self.unit)
                # The matching parental deposit belongs to the parent pool.
                # The external portfolio affects only its returned price.
                returned = borrowed
                self.stats["escrows"] += 1
            else:
                x, returned = self.visit(extended, borrowed, False)
                if len(extended) < self.terminal:
                    self.stats["nontrivial local returns"] += (returned != borrowed)
            reply, _ = self.cal.ask(x)
            labels = label_lp(reply, 2, 1)
            v = tuple((b>a)-(b<a) if a != b else z for a,b,z in zip(y,x,labels))
            gains = market_payoffs(y, v, self.experts, active)
            assert sum(w*g for w,g in zip(wealth,gains)) <= 0
            new = tuple((1-INVEST)*w*(1+ETA*g)+u for w,g,u in zip(wealth,gains,returned))
            assert min(new) > 0 and sum(new) <= sum(wealth)
            wealth = new
            prices.append(x)
            self.stats["calibration responses"] += 1
            self.stats["inherited outer pivot uses"] += sum(
                bool(row) and e.pivot is not None and any(
                    e.pivot[0] < k <= len(history) for k in self.cuts
                ) for e,row in zip(self.experts,active)
            )
        return coordinate_median(prices), wealth


def check_trees():
    counts = Counter()
    for cuts in ((1,), (2,), (1,2)):
        for sign in (-1,1):
            sim = ReferenceTree(cuts, sign)
            sim.run_block(())
            endpoints = (0, *cuts, sim.terminal)
            ds = [j-i for i,j in zip(endpoints,endpoints[1:])]
            roots, quotes, _ = count_tree(ds, sim.normal, sim.root_fanout)
            assert sim.stats["unit accounts"] == roots
            assert sim.stats["calibration responses"] == quotes == len(sim.cal.successful)
            assert sim.stats["escrows"] == roots-1
            assert sim.stats["different external accounts"] > 0
            assert sim.stats["inherited outer pivot uses"] > 0
            counts.update(sim.stats)
            counts["runs"] += 1
            counts["distinct prices over runs"] += len(sim.observed)
    assert counts["nontrivial local returns"] > 0
    return dict(counts)


if __name__ == "__main__":
    print("Upper bounds on six mixed-model market exponents:", check_budgets())
    print("Exact escrow / inherited-price / calibration checks:", check_trees())
