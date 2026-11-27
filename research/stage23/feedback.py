"""Exact one-sided support tests on a bounded window of real calibration replies."""

from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage16.check_basis import box_maxima
from research.stage17.real_trace import RecodedRayCalibration


def ceiling(x):
    return -((-x.numerator) // x.denominator)


def possible_side(history, side, n, width):
    """Greatest allowed demand at each coordinate; None denotes no possible support."""
    upper = [None] * n
    choices = [tuple(i for i, z in enumerate(labels) if z == side)
               for _, labels in history]
    for selected in product(*choices):
        winners = tuple(dict.fromkeys(selected))
        # Normalized demands lie in [0,width]. A bad integer must lose strictly.
        edges = []
        for (price, labels), j in zip(history, selected, strict=True):
            edges.extend((j, v, ceiling(side * (price[v] - price[j])) - 1)
                         for v in winners if labels[v] != side)
        caps = dict.fromkeys(winners, width)
        for _ in winners:
            old = caps.copy()
            for j, v, weight in edges:
                caps[v] = min(caps[v], old[j] + weight)
            if old == caps:
                break
        else:
            # All winners have an upper edge from a common source. A relaxation
            # after |winners|-1 inter-winner edges proves a negative cycle.
            if winners:
                continue
        if any(x < 0 for x in caps.values()):
            continue
        for i in range(n):
            value = min([width] + [
                caps[j] + ceiling(side * (p[i] - p[j])) - 1
                for (p, labels), j in zip(history, selected, strict=True) if labels[i] != side
            ])
            if value >= 0 and (upper[i] is None or upper[i] < value):
                upper[i] = value
    return tuple(upper)


def classify(history, n, width):
    plus = possible_side(history, 1, n, width)
    minus = possible_side(history, -1, n, width)
    # Zero is a valid normalized demand. Only None excludes a side.
    return tuple(1 if neg is None and pos is not None else
                 -1 if pos is None and neg is not None else 0
                 for pos, neg in zip(plus, minus, strict=True))


def brute(history, side, n, width):
    result = [None] * n
    for demand in product([None, *range(width + 1)], repeat=n):
        support = [i for i, a in enumerate(demand) if a is not None]
        if not support:
            continue
        for p, labels in history:
            scores = {i: demand[i] - side * p[i] for i in support}
            best = max(scores.values())
            if any(labels[i] != side for i in support if scores[i] == best):
                break
        else:
            for i in support:
                if result[i] is None or result[i] < demand[i]:
                    result[i] = demand[i]
    return tuple(result)


def check_windows():
    from random import Random
    rng = Random(2319)
    counts = {"comparisons": 0, "two_sided_targets": 0, "impossible_sides": 0}
    for n in range(1, 6):
        for width in (0, 1, 3):
            for s in range(5):
                for _ in range(7):
                    hist = [(tuple(F(rng.randrange(-5, 6), rng.choice((1, 1, 2, 3))) for _ in range(n)),
                             tuple(rng.choice((-1, 1)) for _ in range(n))) for _ in range(s)]
                    both = []
                    for h in (1, -1):
                        got = possible_side(hist, h, n, width)
                        assert got == brute(hist, h, n, width)
                        both.append(got)
                        counts["comparisons"] += 1
                        counts["impossible_sides"] += sum(x is None for x in got)
                    counts["two_sided_targets"] += sum(x is not None and y is not None
                                                       for x, y in zip(*both, strict=True))
    return counts


def ray_trace(slope, width, target=1):
    # The nonzero minors are signed powers of two. Nonzero slopes give a
    # circuit of width abs(log2(|slope|)); the coordinate axes have width zero.
    calibration = RecodedRayCalibration([[F(1), slope]], [[-slope, F(1)]])
    history = []
    def ask(price):
        table, _, _, _ = calibration.terminal_chart(price)
        maxima = box_maxima(table, -calibration.eps, F(2))
        z = tuple(1 if maxima[i] >= F(1, 4) else -1 for i in range(2))
        history.append((tuple(price), z))
        return z
    first = ask((0, 0))
    # Probe the current labeling once at a large spread. When both anchors
    # survive, use the complete two-coordinate endpoint bracket.
    found = classify(history, 2, width)
    if not found[target]:
        ask(tuple((width + 1) * z for z in first))
        found = classify(history, 2, width)
    if not found[target]:
        # In a mixed two-coordinate reply both-label words are (s,-s).
        # At price (0,x), they cut the two possible signed demand differences
        # in opposite directions. Bisection retains both endpoints.
        low, high = -width - 1, width + 1
        def observe(x):
            price = (0, x)
            previous = next((z for p, z in history if p == price), None)
            return previous if previous is not None else ask(price)
        left, right = observe(low), observe(high)
        found = classify([history[0], ((0, low), left), ((0, high), right)], 2, width)
        # A same-sign response already excludes the entire other side.
        if not found[target]:
            assert left == (-1, 1) and right == (1, -1)
            while high - low > 1:
                mid = (low + high) // 2
                z = observe(mid)
                if z == left:
                    low = mid
                elif z == right:
                    high = mid
                else:
                    found = classify([((0, mid), z)], 2, width)
                    break
            if not found[target]:
                found = classify([((0, low), left), ((0, high), right)], 2, width)
    truth = (1 if target == 0 else -1) if slope == 0 else (1 if slope > 0 else -1)
    assert found[target] == truth
    return {"slope": str(slope), "width": width, "target": target, "side": truth,
            "successful_quotes": len(history), "calibration_restarts": calibration.restarts,
            "feedback": [[list(p), list(z)] for p, z in history]}


if __name__ == "__main__":
    print(json.dumps({"windows": check_windows(),
                      "rays": [ray_trace(F(0), 127)] + [ray_trace(sign * F(1, 2**p), w)
                               for sign, p, w in ((1, 1, 16), (-1, 1, 16),
                                                   (1, 23, 127), (-1, 23, 127))]},
                     sort_keys=True))
