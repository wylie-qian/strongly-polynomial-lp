"""Exact fixed-type history market, including four or more response types.

The history arrangement has dimension k-1: retain all comparisons between
the anchor and the first k-1 maxima, and index the last maximum's bounds.
For fixed k this uses O_k((h+1)^(k-1)) cells, not enumeration over R or
over every historical winner sequence.  This is a reference implementation,
not a claim that k is bounded on all real LP histories.
"""

from bisect import bisect_left, bisect_right
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import json
import sys

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE / "stage17"))
sys.path.insert(0, str(BASE / "stage16"))
from check_trajectory import _integrate_product, _newton_coefficients, compress_history
from three_type_market import _ancestors, _cover, _intervals, _rectangle
from symbolic_pool import _moment, _tighten, _winner_zones


class FixedTypeIndex:
    """Orthogonal range extrema in binom(k,2) fixed difference directions."""

    def __init__(self, rows, k):
        self.k = k
        self.directions = tuple(combinations(range(k), 2))
        locations = [tuple(q[i] - q[j] for i, j in self.directions) for q, _ in rows]
        self.axes = [sorted({v[a] for v in locations}) for a in range(len(self.directions))]
        self.scales = [1 << max(0, (len(axis) - 1).bit_length()) for axis in self.axes]
        self.data = {}
        for point, (q, good) in zip(locations, rows):
            paths = [_ancestors(scale + bisect_left(axis, v))
                     for axis, scale, v in zip(self.axes, self.scales, point)]
            offset = tuple(q[k] - q[i] for i in range(k))
            for record in product(*paths):
                bucket = self.data.setdefault(record, {})
                low, high = bucket.setdefault(good, (list(offset), list(offset)))
                for i, v in enumerate(offset):
                    low[i] = min(low[i], v)
                    high[i] = max(high[i], v)

    def bounds(self, point):
        covers = []
        for (i, j), axis, scale in zip(self.directions, self.axes, self.scales):
            v = point[i] - point[j]
            lo, hi = bisect_left(axis, v), bisect_right(axis, v)
            ranges = ((-1, hi, len(axis)), (0, lo, hi), (1, 0, lo))
            covers.append([(sign, _cover(scale, l, r))
                           for sign, l, r in ranges if l < r])
        lower, upper = [None] * self.k, [None] * self.k
        for choices in product(*covers):
            signs, nodes = zip(*choices) if choices else ((), ())
            top = set(range(self.k))
            for (i, j), sign in zip(self.directions, signs):
                if sign < 0:
                    top.discard(i)
                elif sign > 0:
                    top.discard(j)
            if not top:
                continue
            winner = min(top)
            for record in product(*nodes):
                for good, (row_low, row_high) in self.data.get(record, {}).items():
                    base_good = all(good[i] for i in top)
                    if not base_good and not good[self.k]:
                        return None
                    if not base_good:
                        v = row_high[winner] + 1
                        lower[winner] = v if lower[winner] is None else max(lower[winner], v)
                    elif not good[self.k]:
                        v = row_low[winner] - 1
                        upper[winner] = v if upper[winner] is None else min(upper[winner], v)
        return lower, upper


def fixed_cells(rows, sizes, bound):
    k = len(sizes)
    index = FixedTypeIndex(rows, k)
    cuts = [sorted({v + shift for v in axis for shift in (0, 1)}) for axis in index.axes]
    max_price = max([bound, *(abs(v) for q, _ in rows for v in q)])
    absent = -max_price - bound - 2
    for mask in product(*[(False, True) if m else (False,) for m in sizes]):
        intervals = [(0, 0)] + [(-bound, bound) if present else (absent, absent)
                                for present in mask]
        cells = [_rectangle(tuple(a for a, _ in intervals), tuple(b for _, b in intervals))]
        for (i, j), thresholds in zip(index.directions, cuts):
            refined = []
            for zone in cells:
                for lo, hi in _intervals(thresholds, -zone[j][i], zone[i][j]):
                    part = _tighten(zone, i, j, hi)
                    if part is not None:
                        part = _tighten(part, j, i, -lo)
                    if part is not None:
                        refined.append(part)
            cells = refined
        for zone in cells:
            # A closed difference matrix gives this integral feasible point.
            point = tuple(zone[i][0] for i in range(k))
            result = index.bounds(point)
            if result is None:
                continue
            lower, upper = result
            for i in range(k):
                if zone is not None and lower[i] is not None:
                    zone = _tighten(zone, i, k, -lower[i])
                if zone is not None and upper[i] is not None:
                    zone = _tighten(zone, k, i, upper[i])
            if zone is not None:
                yield mask, zone


def all_top_zone(zone, q, winners):
    w = winners[0]
    for j in range(len(q)):
        if j != w:
            delta = q[j] - q[w]
            zone = _tighten(zone, j, w, delta - int(j not in winners))
            if j in winners and zone is not None:
                zone = _tighten(zone, w, j, -delta)
            if zone is None:
                return None
    return zone


class FixedTypePool:
    def __init__(self, bound, sizes, rows):
        self.bound, self.sizes = bound, sizes
        # The only candidate in dimension one is the compulsory anchor.
        if not sizes:
            self.cells = [((), ((0,),))] if all(good[0] for _, good in rows) else []
        else:
            self.cells = list(fixed_cells(rows, sizes, bound))
        self.count = sum(self._sum(zone, mask, sizes) for mask, zone in self.cells)

    @lru_cache(maxsize=8192)
    def _factor(self, m, good, present, price):
        if not present:
            return (1,)
        degree = m - 1 + int(price is not None)
        values = []
        for x in range(degree + 1):
            v = x + self.bound + 1
            mass = ((v + 1)**good - v**good) * v**(m - good)
            values.append(mass if price is None else mass * (x - price))
        return tuple(_newton_coefficients(values))

    def _sum(self, zone, mask, good, priced=0, price=None):
        # Singleton classes have unit weight. Cache their ordinary lattice
        # moments rather than repeatedly performing polynomial interpolation.
        # The arrangement and range-index construction remain independent of
        # SymbolicPool's support-by-support history decomposition.
        if all(m <= 1 for m in self.sizes):
            if any(present and not g for present, g in zip(mask, good)):
                return 0
            count = _moment(zone, 0)
            return count if price is None else _moment(zone, priced) - price * count
        factors = [self._factor(m, g, present, price if i == priced else None)
                   for i, (m, g, present) in enumerate(zip(self.sizes, good, mask), start=1)]
        return _integrate_product(zone, factors)

    def value(self, q):
        if len(q) != len(self.sizes) + 1 or q[0] != 0 or any(
                not isinstance(v, int) or abs(v) > self.bound + 1 for v in q):
            raise ValueError("expected an anchored integer price in the box or its unit neighborhood")
        return sum(self._sum(part, mask, self.sizes, w, q[w])
                   for mask, zone in self.cells
                   for w, part in _winner_zones(zone, q, (True,) * len(q)) if w)

    def compatible_count(self, q, anchor_good, counts):
        if len(q) != len(self.sizes) + 1 or q[0] != 0 or any(
                not isinstance(v, int) or abs(v) > self.bound + 1 for v in q):
            raise ValueError("price outside the supported anchored box neighborhood")
        total = 0
        for mask, zone in self.cells:
            for choices in product((False, True), repeat=len(q)):
                winners = tuple(i for i, chosen in enumerate(choices) if chosen)
                if not winners or (choices[0] and not anchor_good):
                    continue
                if any(w and not mask[w - 1] for w in winners):
                    continue
                part = all_top_zone(zone, q, winners)
                if part is not None:
                    good = tuple(g if choices[i + 1] else m
                                 for i, (m, g) in enumerate(zip(self.sizes, counts)))
                    total += self._sum(part, mask, good)
        return total


def subset_scaled_quote(n, bound, groups, objective):
    """Exact L-natural steepest descent with the canonical lexicographic tie.

    Each scale is minimized by testing all up/down subset moves.  A scale
    starts at the preceding scale's optimum; proximity bounds its moves for
    fixed k.  Objective values and tie comparisons are exact integers.
    """
    k = len(groups)
    masks = tuple(product((0, 1), repeat=k))[1:]
    center = (0,) * k

    @lru_cache(maxsize=None)
    def key(point):
        return objective(point), point

    step = 1 << bound.bit_length()
    while step:
        origin = center
        while True:
            best = center
            for sign in (-1, 1):
                for mask in masks:
                    trial = tuple(v + sign * step * m for v, m in zip(center, mask))
                    if (all(abs(v) <= bound for v in trial)
                            and all(abs(v - u) <= k * step for v, u in zip(trial, origin))
                            and key(trial) < key(best)):
                        best = trial
            if best == center:
                break
            center = best
        step //= 2
    full = [0] * n
    for value, group in zip(center, groups):
        for j in group:
            full[j] = value
    return tuple(full)


class FixedTypeMarket:
    def __init__(self, n, radius, target, history, max_types=4):
        if not isinstance(n, int) or not isinstance(target, int) or not 0 <= target < n:
            raise ValueError("invalid dimension or target")
        if not isinstance(radius, int) or radius < 1:
            raise ValueError("expected an integer radius at least one")
        self.n, self.target, self.bound = n, target, radius - 1
        for price, labels in history:
            if len(price) != n or len(labels) != n:
                raise ValueError("history record has the wrong dimension")
            if any(not isinstance(v, int) for v in price) or price[target] != 0:
                raise ValueError("history prices must be integer and normalized at the target")
            if any(abs(v) > self.bound for v in price):
                raise ValueError("historical price outside the declared candidate box")
            if any(v not in (-1, 1) for v in labels):
                raise ValueError("labels must be plus or minus one")
        self.groups, records = compress_history(n, target, history)
        if len(self.groups) > max_types:
            raise ValueError("more response types than the declared fixed limit")
        self.sizes = tuple(len(g) for g in self.groups)
        self.pools = {}
        for s in (1, -1):
            rows = [(tuple(s * p for p in q), tuple(z == s for z in labels))
                    for q, labels in records]
            self.pools[s] = FixedTypePool(self.bound, self.sizes, rows)

    def quote(self):
        if any(not pool.count for pool in self.pools.values()):
            raise ValueError("already decided or inconsistent")
        def objective(point):
            return sum(self.pools[-s].count * pool.value((0, *(s * v for v in point)))
                       for s, pool in self.pools.items())
        return subset_scaled_quote(self.n, self.bound, self.groups, objective)

    def followup_counts(self, price, labels):
        if any(price[j] != price[g[0]] for g in self.groups for j in g):
            raise ValueError("the last quote split an old response type")
        point = tuple(price[g[0]] - price[self.target] for g in self.groups)
        if any(abs(v) > self.bound for v in point):
            raise ValueError("price outside the anchored candidate box")
        return tuple(pool.compatible_count(
            (0, *(s * p for p in point)), labels[self.target] == s,
            tuple(sum(labels[j] == s for j in g) for g in self.groups))
            for s, pool in self.pools.items())


def checks():
    from random import Random
    from symbolic_pool import SymbolicPool
    from demand_search import DemandSearch
    rng = Random(1804)
    out = {"seed": 1804, "value_and_count_checks": 0, "split_reply_checks": 0,
           "full_quote_checks": 0, "max_types_observed": 0, "max_cells": 0}
    for n in (4, 5, 6, 7):
        for radius in (2, 3):
            for sample in range(5):
                t = sample % n
                hidden = [[j for j in range(n) if j != t and j % 4 == a] for a in range(4)]
                history = []
                for _ in range(sample + 1):
                    groups, _ = compress_history(n, t, history)
                    p = [0] * n
                    z = [rng.choice((-1, 1)) for _ in range(n)]
                    for group in groups:
                        v = rng.randrange(1 - radius, radius)
                        for j in group:
                            p[j] = v
                    for group in hidden:
                        v = rng.choice((-1, 1))
                        for j in group:
                            z[j] = v
                    history.append((tuple(p), tuple(z)))
                market = FixedTypeMarket(n, radius, t, history)
                out["max_types_observed"] = max(out["max_types_observed"], len(market.groups))
                point = tuple(rng.randrange(1 - radius, radius) for _ in market.groups)
                price = [0] * n
                for v, group in zip(point, market.groups):
                    for j in group:
                        price[j] = v
                fresh = tuple(rng.choice((-1, 1)) for _ in range(n))
                updated = market.followup_counts(price, fresh)
                for (s, pool), count in zip(market.pools.items(), updated):
                    expected = SymbolicPool(radius, s, t, n, history).evaluate(price)
                    assert (pool.count, pool.value((0, *(s * v for v in point)))) == expected
                    check = SymbolicPool(radius, s, t, n, [*history, (tuple(price), fresh)])
                    assert count == check.count
                    out["value_and_count_checks"] += 1
                    out["split_reply_checks"] += 1
                    out["max_cells"] = max(out["max_cells"], len(pool.cells))
                if n <= 5 and radius == 2 and all(pool.count for pool in market.pools.values()):
                    assert market.quote() == DemandSearch(n, radius, history, (t,)).quote()
                    out["full_quote_checks"] += 1
    # Five and six types test the implemented fixed-k extension. These are
    # value/count checks on specified histories, not LP-reachability claims.
    for k in (5, 6):
        n, radius, t = k + 1, 2, 0
        history = []
        for bit in range(3):
            groups, _ = compress_history(n, t, history)
            price = [0] * n
            for group in groups:
                v = rng.randrange(-1, 2)
                for j in group:
                    price[j] = v
            labels = (1, *(1 if (j >> bit) & 1 else -1 for j in range(1, n)))
            history.append((tuple(price), tuple(labels)))
        market = FixedTypeMarket(n, radius, t, history, max_types=k)
        assert len(market.groups) == k
        out["max_types_observed"] = k
        price = (0,) * n
        fresh = tuple(rng.choice((-1, 1)) for _ in range(n))
        updated = market.followup_counts(price, fresh)
        for (s, pool), count in zip(market.pools.items(), updated):
            expected = SymbolicPool(radius, s, t, n, history).evaluate(price)
            assert (pool.count, pool.value(price)) == expected
            assert count == SymbolicPool(radius, s, t, n, [*history, (price, fresh)]).count
            out["value_and_count_checks"] += 1
            out["split_reply_checks"] += 1
            out["max_cells"] = max(out["max_cells"], len(pool.cells))
    for labels in ((1,), (-1,)):
        market = FixedTypeMarket(1, 2, 0, [])
        assert market.followup_counts((0,), labels) == ((1, 0) if labels[0] == 1 else (0, 1))
        after = FixedTypeMarket(1, 2, 0, [((0,), labels)])
        assert tuple(p.count for p in after.pools.values()) == market.followup_counts((0,), labels)
    out["anchor_only_checks"] = 2
    print(json.dumps(out, indent=2))
    return out


if __name__ == "__main__":
    result = checks()
    Path(__file__).with_name("four_type_checks.json").write_text(json.dumps(result, indent=2) + "\n")
