"""Certified returns from the weighted-median box of an actual detached call."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.full_market import CheckpointTree, best_price, menu_gain, weighted_leaf
from research.stage21.check_block_cost import PARAMS
from research.stage16.check_basis import box_maxima


def prefix_box(path, boosts):
    """Extremal lower weighted medians, allowing every remaining price."""
    tail = prod(boosts[len(path):])
    total = prod(boosts)
    if tail * tail >= total:
        return None
    lo, hi = [], []
    for column in zip(*path, strict=True):
        order = sorted(zip(column, boosts[:len(path)], strict=True))
        cuts = []
        for before in (tail, 1):
            weight = before
            for value, boost in order:
                weight *= boost
                if weight * weight >= total:
                    cuts.append(value)
                    break
        assert len(cuts) == 2 and cuts[0] <= cuts[1]
        lo.append(cuts[0])
        hi.append(cuts[1])
    return tuple(lo), tuple(hi)


def axis_price(lo, hi, query):
    varying = [i for i, (l, u) in enumerate(zip(lo, hi, strict=True)) if l < u]
    assert len(varying) <= 1
    if not varying:
        return lo
    i, = varying
    l, u = lo[i], hi[i]
    while l < u:
        middle = (l + u) // 2
        point = (*lo[:i], middle, *lo[i+1:])
        if query(point)[i] == 1:
            l = middle + 1
        else:
            u = max(l, middle - 1)
    return (*lo[:i], l, *lo[i+1:])


def predicted_corner(lo, hi, labels):
    return tuple(u if z == 1 else l for l, u, z in zip(lo, hi, labels, strict=True))


def check_certificate(lo, hi, transcript, output, visible_gap=0):
    """Audit all small integral translated demands and all nonempty supports."""
    count = 0
    for side in (-1, 1):
        signed_lo = [min(side*l, side*u) for l, u in zip(lo, hi, strict=True)]
        signed_hi = [max(side*l, side*u) for l, u in zip(lo, hi, strict=True)]
        # None omits a slot. One extra value below the face covers inactive slots.
        choices = [[None, *range(l-1, u+1)] for l, u in zip(signed_lo, signed_hi, strict=True)]
        for bids in product(*choices):
            support = [i for i, a in enumerate(bids) if a is not None]
            if not support:
                continue
            for p, z in transcript:
                top = max(bids[i]-side*p[i] for i in support)
                if any(z[i] != side and top-(bids[i]-side*p[i]) <= visible_gap for i in support):
                    break
            else:
                assert all(bids[i] <= side*output[i] for i in support)
                count += 1
    return count


class FaceTree(CheckpointTree):
    def __init__(self, sign, allow_stop, *, tilted=False, longer=False, required_slots=0,
                 matrix_margin=False):
        super().__init__(sign, 3, {0: 3, 2: 3}, long_fan=(7, 1, 3) if longer else 3,
                         inner_fan=5 if longer else 3)
        if tilted:
            from research.stage17.real_trace import RecodedRayCalibration
            self.calibration = RecodedRayCalibration([[1, Fraction(1, 8)]], [[-Fraction(1, 8), 1]])
        self.allow_stop = allow_stop
        self.required_slots = required_slots
        self.matrix_margin = matrix_margin
        self.observed = {}
        self.events = Counter()

    def label(self, price):
        z = super().label(price)
        assert self.observed.setdefault(price, z) == z
        return z

    def soft_label(self, point, theta):
        table, _, _, _ = self.calibration.terminal_chart(point)
        delta = Fraction(2*self.n, 1 << self.calibration.precision)
        maxima = box_maxima(table, -delta, Fraction(2))
        assert all(min(maxima[i], maxima[i+self.n]) < theta for i in range(self.n))
        self.counts["actual label calls"] += 1
        return tuple(1 if m >= theta else -1 for m in maxima[:self.n])

    def run_node(self, path, funds, block_root):
        if not self.allow_stop or not path or not block_root:
            return super().run_node(path, funds, block_root)
        bounds = prefix_box(path, self.boosts)
        if bounds is None:
            return super().run_node(path, funds, block_root)
        lo, hi = bounds
        varying = sum(l != u for l, u in zip(lo, hi, strict=True))
        self.events[f"face dimension {varying}"] += 1
        evidence = []
        spent = gap = 0

        def query(p):
            z = self.label(p)
            evidence.append((p, z))
            return z

        if varying <= 1:
            output = axis_price(lo, hi, query)
            spent = len(evidence)
            self.events["axis returns" if varying else "singleton returns"] += 1
        else:
            # This test has only two coordinates. On larger faces try a
            # fixed list of corners or restrict enumeration to bounded d.
            for price in product(*(sorted({l, u}) for l, u in zip(lo, hi, strict=True))):
                z = self.observed.get(price)
                if z is not None and price == predicted_corner(lo, hi, z):
                    evidence.append((price, z))
                    output = price
                    self.events["cached outward returns"] += 1
                    break
            else:
                width = max(u-l for l, u in zip(lo, hi, strict=True))
                theta = Fraction(1, 16*(1+isqrt(self.n-1)))
                if not self.matrix_margin or width > (1//(3*theta)).bit_length():
                    return super().run_node(path, funds, block_root)
                gap = width-1
                assert 3*theta*(1 << gap) <= 1
                p = tuple((l+u)//2 for l, u in zip(lo, hi, strict=True))
                z = self.soft_label(p, theta)
                evidence.append((p, z))
                output = predicted_corner(lo, hi, z)
                self.events[f"new matrix margins at width {width}"] += 1
                spent = 1
        self.events["compatible demand profiles checked"] += check_certificate(lo, hi, evidence, output, gap)
        self.events["new face queries"] += spent
        # Before an early return, pay any outstanding ancestor work using
        # genuine original probes. This fixture's detached block is last.
        assert len(path)+1 == self.depth
        guard = max(0, self.required_slots-spent)
        assert guard <= self.long_fans[-1]
        pool, params = self.pools[self.types[-1]], PARAMS[self.types[-1]]
        for _ in range(guard):
            price, menus = best_price(pool, funds, path, self.n)
            result = weighted_leaf((*path, price), self.boosts)
            labels = self.label(result)
            feedback = tuple((x > y)-(x < y) if x != y else z
                             for x, y, z in zip(result, price, labels, strict=True))
            gains = [menu_gain(h, menu, price, feedback) for h, menu in menus]
            assert sum(w*g for w, g in zip(funds, gains, strict=True)) <= 0
            funds = [w*((1-params.c)*(1+params.eta*g)+params.c)
                     for w, g in zip(funds, gains, strict=True)]
        self.events["ordinary probes paying for parent work"] += guard
        # Its caller refunds only the frozen capital and ignores this balance.
        return output, funds


def exhaustive():
    tested_medians = corner_tests = unit_tests = axis_tests = margin_tests = 0
    for boosts in ((4, 4, 4), (4, 4, 9, 4), (4, 9, 16, 4, 9)):
        for depth in range(1, len(boosts)):
            for path in product((-2, 0, 3), repeat=depth):
                known = tuple((p,) for p in path)
                bounds = prefix_box(known, boosts)
                if bounds is None:
                    continue
                completions = (known + tuple((p,) for p in tail)
                               for tail in product((-5, -1, 6), repeat=len(boosts)-depth))
                outcomes = [weighted_leaf(points, boosts)[0] for points in completions]
                assert bounds == ((min(outcomes),), (max(outcomes),))
                tested_medians += len(outcomes)
    for lo, hi in (((-2, 0), (2, 1)), ((-1, -2), (0, -1)), ((0, -2), (0, 2))):
        for z in product((-1, 1), repeat=2):
            corner = predicted_corner(lo, hi, z)
            corner_tests += check_certificate(lo, hi, [(corner, z)], corner)
            if all(u-l <= 1 for l, u in zip(lo, hi, strict=True)):
                center = tuple(Fraction(l+u, 2) for l, u in zip(lo, hi, strict=True))
                unit_tests += check_certificate(lo, hi, [(center, z)], corner)
    lo, hi = (-9, 0), (11, 0)
    for bits in product((-1, 1), repeat=(hi[0]-lo[0]).bit_length()):
        transcript = []

        def reply(point):
            z = (bits[len(transcript)], -1)
            transcript.append((point, z))
            return z

        result = axis_price(lo, hi, reply)
        axis_tests += check_certificate(lo, hi, transcript, result)
    for widths in product(range(1, 6), repeat=2):
        l = (-2, 3)
        u = tuple(x+w for x, w in zip(l, widths, strict=True))
        middle = tuple((x+y)//2 for x, y in zip(l, u, strict=True))
        for z in product((-1, 1), repeat=2):
            margin_tests += check_certificate(l, u, [(middle, z)], predicted_corner(l, u, z),
                                              max(widths)-1)
    for n in (1, 2, 9, 10, 63, 64, 10**10, 10**20+1):
        delta = Fraction(1, 2_000_000*n*n)
        theta = Fraction(1, 16 * (1+isqrt(n-1)))
        assert theta*theta/16 > 7*n*delta and delta <= theta/16
    a = PARAMS[5].a_upper
    assert 4 + a/8 == Fraction("8.10025") and 4+(6+4*a)/8 == Fraction("21.151")
    return {"median completions": tested_medians, "outward-corner profiles": corner_tests,
            "unit-box profiles": unit_tests, "bisection profiles": axis_tests,
            "integral visibility-margin profiles": margin_tests}


def check():
    rows = []
    for sign, tilted, longer in ((-1, False, False), (1, False, False), (1, True, True)):
        base = FaceTree(sign, False, tilted=tilted, longer=longer)
        fast = FaceTree(sign, True, tilted=tilted, longer=longer)
        full, _ = base.run()
        reduced, _ = fast.run()
        before = base.counts["actual label calls"]
        after = fast.counts["actual label calls"]
        assert after < before and fast.events["singleton returns"]
        assert base.calibration.restarts == fast.calibration.restarts == int(tilted)
        row = {"ray": str(Fraction(1, 8) if tilted else sign*Fraction(1, 2)),
               "full answered calls": before, "shortcut answered calls": after,
               "failed cold calls in each run": fast.calibration.restarts,
               "full attempted calls": before+base.calibration.restarts,
               "shortcut attempted calls": after+fast.calibration.restarts, "full output": full,
               "shortcut output": reduced, **dict(fast.events)}
        if not longer:
            soft = FaceTree(sign, True, matrix_margin=True)
            soft_output, _ = soft.run()
            assert soft_output == reduced and soft.counts["actual label calls"] < after
            row["matrix margin attempts including failures"] = soft.counts["actual label calls"]+soft.calibration.restarts
            row["certified margin widths"] = {k: v for k, v in soft.events.items()
                                              if k.startswith("new matrix margins")}
        else:
            gated = FaceTree(sign, True, tilted=tilted, longer=True, required_slots=2)
            gated_output, _ = gated.run()
            assert gated_output == reduced and after < gated.counts["actual label calls"] < before
            assert fast.events["axis returns"] and fast.events["new face queries"]
            assert gated.calibration.restarts == base.calibration.restarts
            row["guarded answered calls"] = gated.counts["actual label calls"]
            row["guarded attempted calls"] = gated.counts["actual label calls"]+gated.calibration.restarts
            row["regular probes paying two-slot quotas"] = gated.events["ordinary probes paying for parent work"]
        rows.append(row)
    wide = {}
    for name, stop, margin in (("full", False, False), ("ordinary", True, False), ("margin", True, True)):
        tree = FaceTree(1, stop, matrix_margin=margin)
        tree.inner_fan = 31
        result, counts = tree.run()
        assert tree.calibration.restarts == 0
        # The original row [1,1/2] witnesses the positive side at both coordinates.
        assert all(x > 0 for x in result)
        wide[name] = {"attempts": counts["actual label calls"], "output": result}
        if margin:
            wide[name]["certified margin widths"] = {
                k: v for k, v in tree.events.items() if k.startswith("new matrix margins")
            }
            assert tree.events["new matrix margins at width 4"] == 2
    assert wide["margin"]["attempts"] < wide["ordinary"]["attempts"] < wide["full"]["attempts"]
    return {"finite checks": exhaustive(), "real calibrated traces": rows, "width-four closed run": wide}


if __name__ == "__main__":
    print(check())
