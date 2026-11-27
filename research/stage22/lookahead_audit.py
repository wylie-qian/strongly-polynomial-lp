"""Replay per-group speculative refunds against an actual two-block LP tree."""

from fractions import Fraction
from itertools import product
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21 import full_market as market


class BoundaryTree(market.CheckpointTree):
    def __init__(self, sign):
        super().__init__(sign, 3, {0: 3, 2: 3}, (3, 3, 1), 3, Fraction(1, 2**60))
        self.events = []
        self.frames = []
        # Several different winning patterns, with both coordinate slots on the positive side.
        self.sample = [i for i, e in enumerate(self.pools[3])
                       if e.side == 1 and all(b is not None for b in e.bids) and e.pivot is None]
        self.quote_feedback = []

    def slice(self, sequence):
        return tuple(sequence[i] for i in self.sample)

    def run_node(self, path, funds, block_root):
        if block_root and len(path) == 2:
            # The immediate parent always settles. Walk through the ordinary
            # ancestors only while their child has now issued its last probe.
            length = 1
            for used, quota in reversed(self.frames[1:]):
                if used < quota:
                    break
                length += 1
            self.events.append(("boundary", length))
        quota = self.long_fans[len(path)] if block_root else self.inner_fan
        self.frames.append([0, quota])
        try:
            result, output = super().run_node(path, funds, block_root)
            if not path:
                self.events.append(("final", self.slice(output)))
            return result, output
        finally:
            self.frames.pop()

    def capture(self):
        select, gain = market.best_price, market.menu_gain

        def trace_select(pool, funds, path, n):
            p, menus = select(pool, funds, path, n)
            self.frames[-1][0] += 1
            self.quote_feedback.append([len(path), len(menus)])
            if len(path) < 2:
                self.events.append(("offer", p, self.slice(menus), self.slice(funds)))
            return p, menus

        def trace_gain(side, menu, p, feedback):
            entry = self.quote_feedback[-1]
            entry[1] -= 1
            if entry[1] == 0:
                depth, _ = self.quote_feedback.pop()
                if depth < 2:
                    self.events.append(("feedback", feedback))
            return gain(side, menu, p, feedback)

        with patch.object(market, "best_price", trace_select), patch.object(market, "menu_gain", trace_gain):
            price, counts = self.run()
        assert not self.quote_feedback
        return price, counts["actual label calls"]


def exercise(sign):
    tree = BoundaryTree(sign)
    result, actual_labels = tree.capture()
    pars = market.PARAMS[3]
    labels = tuple(product((-1, 1), repeat=2))
    pending, futures = [], {}
    funds, path = tree.slice(tree.units[3]), ()
    boundaries = prepared = actual = nontrivial = 0
    prefixes = []
    for event, *payload in tree.events:
        if event == "offer":
            p, menus, observed_funds = payload
            assert not futures and funds == observed_funds
            parked = tuple((1 - pars.c) * x for x in funds)
            pending.append((p, menus, parked))
            funds = tuple(pars.c * x for x in funds)
        elif event == "boundary":
            (length,) = payload
            assert not futures and 0 < length <= len(pending)
            boundaries += 1
            prefixes.append(length)
            layer = {(): funds}  # The independent child's refund is its parent's frozen c*w.
            for level in range(length):
                p, menus, parked = pending[-level-1]
                following = {}
                for prior, returned in layer.items():
                    for v in labels:
                        next_funds = tuple(cash * (1 + pars.eta * (market.menu_gain(h, opts, p, v) -
                                                                   tree.fee)) + tail
                                           for cash, (h, opts), tail in zip(parked, menus, returned, strict=True))
                        following[(*prior, v)] = next_funds
                prepared += len(following)
                nontrivial += len(set(following.values())) > 1
                futures.update(following)
                layer = following
            path = ()
        elif event == "feedback":
            (v,) = payload
            path = (*path, v)
            funds = futures[path]
            pending.pop()
            actual += 1
            if len(path) == prefixes[-1]:
                futures = {}
        else:
            assert event == "final" and not pending and not futures and funds == payload[0]
    assert 1 in prefixes and 2 in prefixes and nontrivial
    return dict(sign=sign, result=result, actual_labels=actual_labels, checked_experts=len(tree.sample),
                independent_children=boundaries, hypothetical_prefixes=prepared,
                actual_refunds=actual, double_refunds=prefixes.count(2))


def check():
    return {"real_runs": [exercise(sign) for sign in (-1, 1)]}


if __name__ == "__main__":
    import json
    print(json.dumps(check(), sort_keys=True))
