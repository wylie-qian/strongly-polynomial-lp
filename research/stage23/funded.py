"""Cold two-good LP with independent block starts and an ordinary funded edge.

Enumerates all ordered two-slot groups, both signs, every available pivot
description and all guesses in {1,2}. Tries use shortened depths and fans.
The independent comparator used here fits in four bits per scalar.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage23.packets import Group, ScalarTree, signature
from research.stage16.check_basis import box_maxima
from research.stage17.real_trace import RecodedRayCalibration
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import median, menu_gain


class MenuGroup(Group):
    def __init__(self, side, slots, pivot, prior):
        super().__init__(side, pivot is not None, prior)
        self.slots, self.description = slots, pivot
        self.physical = sorted({(a-b, c-b, a-c)
                                for a, c in product((1, 2), repeat=2)
                                for b in ((1, 2) if self.pivot else (0,))})
        self.reference = {v: self.funds[v] for v in self.physical}

    def menu(self, v, offset):
        return tuple((i, v[d]+offset) for d, i in enumerate(self.slots))

    def active_offset(self, path):
        if self.description is None:
            return 0
        layer, anchor = self.description
        return self.side*path[layer][anchor] if layer < len(path) else None

    def cut_for_price(self, p, offset, tree):
        a, b = self.slots
        widths = (self.side*p[a]-offset, self.side*p[b]-offset, self.side*(p[a]-p[b]))
        for x in widths:
            tree.insert(x)
        return self.refine([[x] for x in widths])


def nested(sign):
    tree = ScalarTree(3)
    calibration = RecodedRayCalibration([[F(1), sign*F(1, 2)]], [[-sign*F(1, 2), F(1)]])
    counts, observed, bids = Counter(), set(), set()
    depths, invest, eta, fee = 3, F(1, 8), F(1, 8), F(1, 4)

    def market():
        prior = tree.snapshot()
        pivots = (None, *product(range(depths), range(2)))
        counts['independent_starts'] += 1
        return [MenuGroup(h, slots, pivot, prior)
                for h, slots, pivot in product((-1, 1), product(range(2), repeat=2), pivots)]

    def ask(p):
        chart, _, _, _ = calibration.terminal_chart(p)
        heights = box_maxima(chart, -calibration.eps, F(2))
        z = tuple(1 if heights[i] >= F(1, 4) else -1 for i in range(2))
        observed.add(z)
        counts['real_quotes'] += 1
        return z

    def node(groups, path, fan):
        returns = []
        for _ in range(fan):
            entry = sum(sum(g.funds.values()) for g in groups)
            offsets = [g.active_offset(path) for g in groups]
            combined = Counter()
            for g, off in zip(groups, offsets, strict=True):
                if off is not None:
                    for v, w in g.quote_grid(32, tree):
                        combined[g.side, g.menu(v, off)] += w
            quotes = [(h, w, menu) for (h, menu), w in combined.items()]
            price, _ = circulation_price(quotes, 2)
            bids.add(price)
            kept_funds, kept_ref, posted = [], [], []
            for g, off in zip(groups, offsets, strict=True):
                if off is None:
                    posted.append({})
                else:
                    cells = g.cut_for_price(price, off, tree)
                    posted.append({v: g.menu(cells[signature(v, g.cuts)], off) for v in g.funds})
                kept_funds.append(g.funds.copy())
                kept_ref.append(g.reference.copy())
                g.funds = {v: invest*w for v, w in g.funds.items()}
                g.reference = {v: invest*w for v, w in g.reference.items()}
            child_path = (*path, price)
            sent = sum(sum(g.funds.values()) for g in groups)
            if len(child_path) == depths:
                result = median(child_path)
            elif len(child_path) == 1:
                result = node(market(), child_path, 3)
                counts['frozen_refunds'] += 1
            else:
                result = node(groups, child_path, 1)
                counts['funded_returns'] += 1
            assert sum(sum(g.funds.values()) for g in groups) <= sent
            z = ask(result)
            feedback = tuple((a > b)-(a < b) if a != b else label
                             for a, b, label in zip(result, price, z, strict=True))
            for g, off, cash, ref, menus in zip(groups, offsets, kept_funds, kept_ref, posted, strict=True):
                for v in g.funds:
                    gain = 0 if off is None else menu_gain(g.side, menus[v], price, feedback)
                    g.funds[v] += (1-invest)*cash[v]*(1+eta*(gain-fee))
                for v in g.reference:
                    gain = 0 if off is None else menu_gain(g.side, g.menu(v, off), price, feedback)
                    g.reference[v] += (1-invest)*ref[v]*(1+eta*(gain-fee))
                    assert g.funds[v] == g.reference[v]
                    counts['physical_balances_checked'] += 1
            assert sum(sum(g.funds.values()) for g in groups) <= entry
            returns.append(result)
        return median(returns)

    # All groups refresh from the persistent scalar tree on each repetition.
    attempts = [node(market(), (), 1) for _ in range(3)]
    assert counts['real_quotes'] == 21 and counts['funded_returns'] == 9
    return {"slope_sign": sign, "attempts": attempts, "median": median(attempts),
            "proposal_values": sorted(bids), "feedback_values": sorted(observed),
            "restarts": calibration.restarts, **counts}


if __name__ == "__main__":
    print(json.dumps([nested(-1), nested(1)], sort_keys=True))
