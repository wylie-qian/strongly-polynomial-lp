"""Find a certified node price with one earlier quote for each missing side."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
from random import Random
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT/'research'/'stage16')]
from research.stage16.check_lp import kernel, positive_circuits
from research.stage28.threshold_audit import soft_labels
from research.stage31.decoder import LayeredMotherChart
from research.stage32 import early
from research.stage32.early import certified_price as previous_selector


@dataclass(frozen=True)
class Votes:
    low: int
    high: int
    positive: int
    negative: int


def quotas(history, fanout):
    if not history or fanout < 1 or fanout % 2 == 0:
        raise ValueError("a nonempty prefix and an odd scheduled fanout are required")
    need = fanout // 2 + 1
    if len(history) < need:
        return ()
    columns = (sorted(values) for values in zip(*(s[2] for s in history), strict=True))
    return tuple(Votes(col[0], col[-1], col[need - 1], col[-need]) for col in columns)


@dataclass(frozen=True)
class Coordinate:
    votes: Votes
    x: int
    y: int
    excludes_plus: bool
    excludes_minus: bool

    def lower(self, upper_shift, width):
        floor = self.votes.positive
        if self.excludes_plus:
            floor = min(floor, upper_shift + self.x - width)
        return max(self.votes.low, floor)

    def ceiling(self):
        if self.excludes_minus:
            return self.votes.high
        return min(self.votes.high, self.votes.negative)

    def permits(self, upper_shift, lower_shift, width):
        floor = self.lower(upper_shift, width)
        if floor > min(self.ceiling(), upper_shift + self.x):
            return False
        return (not self.excludes_minus or
                floor <= max(self.votes.negative, lower_shift + self.y + width))


def admissible_segments(coordinate, c, d, width, minimum, maximum):
    # Each comparison is between constants and translates of the same integer U.
    vote = coordinate.votes
    x, y = coordinate.x, coordinate.y
    constants = (vote.low, vote.positive, coordinate.ceiling(), vote.negative, c+y+width)
    offsets = (x, x-width, d+y+width)
    cuts = {minimum, maximum+1}
    for constant, offset in product(constants, offsets):
        cross = constant-offset
        for start in (cross, cross+1):
            if minimum < start <= maximum:
                cuts.add(start)
    cuts = sorted(cuts)
    for start, end in zip(cuts, cuts[1:]):
        if coordinate.permits(start, min(c, start+d), width):
            yield start, end


def certified_by(p, votes, left, right, width):
    x, labels_x, _ = left
    y, labels_y, _ = right
    top = max(v - a for v, a in zip(p, x, strict=True))
    bottom = min(v - b for v, b in zip(p, y, strict=True))
    return all(v.low <= t <= v.high and
               (v.positive <= t or (sx == -1 and top - (t-a) <= width)) and
               (t <= v.negative or (sy == 1 and (t-b) - bottom <= width))
               for t, v, a, b, sx, sy in zip(p, votes, x, y, labels_x, labels_y, strict=True))


def pair_price(votes, left, right, width):
    if width < 0 or not votes:
        raise ValueError("a nonnegative visibility width and at least one coordinate are required")
    x, labels_x, _ = left
    y, labels_y, _ = right
    coords = [Coordinate(v, a, b, sx == -1, sy == 1)
              for v, a, b, sx, sy in zip(votes, x, y, labels_x, labels_y, strict=True)]
    c = min(i.ceiling()-i.y for i in coords)
    d = min(i.x-i.y for i in coords)
    minimum = min(i.votes.low-i.x for i in coords)
    maximum = max(i.votes.high-i.x for i in coords)
    events = Counter()
    for i in coords:
        for start, end in admissible_segments(i, c, d, width, minimum, maximum):
            events[start] += 1
            events[end] -= 1
    active = 0
    for upper, change in sorted(events.items()):
        active += change
        if active == len(coords):
            lower = min(c, upper+d)
            p = tuple(max(i.lower(upper, width), lower+i.y) for i in coords)
            assert certified_by(p, votes, left, right, width)
            return p
    return None


def certified_price(history, fanout, width=2, extra=()):
    votes = quotas(history, fanout)
    if not votes:
        return None
    if all(i.positive <= i.negative for i in votes):
        return tuple(i.positive for i in votes), 'ordinary'
    # Child payments supply the votes. Extra actual quotes supply only labels.
    # The caller maintains a bounded bank, cleared on a change of epoch.
    if len(extra) > fanout:
        raise ValueError("the extra anchor bank exceeds the scheduled fanout")
    anchors = tuple(history) + tuple(extra)
    for left, right in product(anchors, repeat=2):
        p = pair_price(votes, left, right, width)
        if p is not None:
            return p, 'two_anchor'
    # Earlier per-coordinate choices may use more than two distinct anchors.
    return previous_selector(history, fanout, width)


def record(raw, labels):
    return tuple(raw), tuple(labels), tuple(x+z for x,z in zip(raw, labels, strict=True))


def exhaustive():
    source = Random(33029)
    total = Counter()
    for n in (1, 2, 3):
        for _ in range(130):
            fanout = source.choice((3, 5, 7))
            repeat = source.randint(fanout//2+1, fanout)
            samples = [record([source.randint(-3,3) for _ in range(n)],
                              [source.choice((-1,1)) for _ in range(n)]) for _ in range(repeat)]
            votes = quotas(samples, fanout)
            # Some anchors were taken elsewhere in the same compatible epoch.
            left, right = (record([source.randint(-4,4) for _ in range(n)],
                                  [source.choice((-1,1)) for _ in range(n)]) for _ in range(2))
            width = source.randrange(4)
            wanted = False
            for p in product(*(range(v.low, v.high+1) for v in votes)):
                total['lattice_prices'] += 1
                if certified_by(p,votes,left,right,width):
                    wanted = True
            found = pair_price(votes,left,right,width)
            assert (found is not None) == wanted
            total['accepted_pairs' if wanted else 'excluded_pairs'] += 1
    return dict(total)


def real_examples():
    reports = []
    for side in (-1, 1):
        chart = LayeredMotherChart(((Fraction(1),Fraction(side)),), (0,))
        grid = list(product((-6, -2, 0, 3, 8), repeat=2))
        samples = [record(x, soft_labels(chart, x)[0]) for x in grid]
        improved = 0
        example = None
        for l, r in product(samples, repeat=2):
            history = (l, r)
            if early.certified_price(history, 3) is not None:
                continue
            votes = quotas(history, 3)
            for left, right in product(history, repeat=2):
                p = pair_price(votes, left, right, 2)
                if p is not None:
                    value = max(-side*t for t in p)
                    assert all(max(-side*t for t in j[2]) >= value for j in history)
                    improved += 1
                    if example is None:
                        example = {'raw_and_labels': [(j[0],j[1]) for j in history], 'return': p}
                    break
        # These requests are interface tests. The next run re-prices after every settlement.
        reports.append({'true_side': side, 'extra_ordered_prefixes': improved, 'example': example})
    return reports


def extra_real_return():
    rows = ((1, 0, 1, 1), (0, 1, -1, -1))
    chart = LayeredMotherChart(rows, (0,1))
    raw = ((-8,-14,9,-16), (-2,13,13,-6), (-16,7,-8,-11),
           (11,-9,14,-13), (-1,0,-11,-8), (-14,-1,15,3))
    history = [record(x, soft_labels(chart, x)[0]) for x in raw]
    assert previous_selector(history,7) is None
    choice = certified_price(history,7)
    assert choice is not None and choice[1] == 'two_anchor'
    p = choice[0]
    circuits = []
    for h, equations in ((1,kernel(rows,4)), (-1,rows)):
        for support, demand in positive_circuits(equations,4):
            def residual(price):
                return max(a-h*price[i] for i, a in zip(support,demand,strict=True))
            paid = sum(residual(s[2]) >= residual(p) for s in history)
            assert paid >= 4
            circuits.append({'side': h, 'support': list(support), 'paid': paid})
    assert circuits and not chart.learned
    return {'scheduled': 7, 'actually_queried': 6, 'raw_and_labels': [(s[0],s[1]) for s in history],
            'returned_price': p, 'original_circuit_payments': circuits}


def checks():
    with patch.object(early, 'certified_price', certified_price):
        cold = [early.cold_tree(h, True) for h in (-1, 1)]
    examples = real_examples()
    return {'integer_pair_tests': exhaustive(), 'prescribed_real_prefixes': examples,
            'rank_two_prescribed_prefix': extra_real_return(), 'actual_cold_trees': cold}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
