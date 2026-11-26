"""Long histories with three non-anchor types: exact prices and an arbitrary reply."""

from bisect import bisect_left, bisect_right
from functools import lru_cache
from itertools import product
from random import Random

from check_trajectory import _integrate_product, _newton_coefficients, _scaled_quote, compress_history
from symbolic_pool import _tighten, _winner_zones


def _ancestors(leaf):
    path = []
    while leaf:
        path.append(leaf)
        leaf //= 2
    return path


def _cover(scale, left, right):
    """Disjoint tree nodes covering the half-open rank interval."""
    left, right = left + scale, right + scale
    result = []
    while left < right:
        if left % 2:
            result.append(left)
            left += 1
        if right % 2:
            right -= 1
            result.append(right)
        left //= 2
        right //= 2
    return result


class HistoryRangeIndex:
    """Range extrema of the vertical bounds, split by the four response signs."""

    def __init__(self, rows):
        locations = [(q[1], q[2], q[1] - q[2]) for q, _ in rows]
        self.axes = [sorted({r[i] for r in locations}) for i in range(3)]
        self.scales = [1 << max(0, (len(a) - 1).bit_length()) for a in self.axes]
        self.data = {}
        for r, (q, good) in zip(locations, rows):
            paths = [_ancestors(scale + bisect_left(a, v)) for a, scale, v in
                     zip(self.axes, self.scales, r)]
            offsets = tuple(q[3] - q[i] for i in range(3))
            for record in product(*paths):
                bucket = self.data.setdefault(record, {})
                low, high = bucket.setdefault(good, (list(offsets), list(offsets)))
                for i, v in enumerate(offsets):
                    low[i] = min(low[i], v)
                    high[i] = max(high[i], v)

    def bounds(self, x, y):
        covers = []
        for a, scale, value in zip(self.axes, self.scales, (x, y, x - y)):
            i, j = bisect_left(a, value), bisect_right(a, value)
            # Each key is the sign of the probe minus the stored coordinate.
            intervals = ((-1, j, len(a)), (0, i, j), (1, 0, i))
            covers.append([(sign, _cover(scale, l, r)) for sign, l, r in intervals if l < r])
        lower, upper = [None] * 3, [None] * 3
        for choice in product(*covers):
            (a, b, c), nodes = zip(*choice)
            top = tuple(i for i, is_top in enumerate(
                (a <= 0 and b <= 0, a >= 0 and c >= 0, b >= 0 and c <= 0)) if is_top)
            if not top:
                continue
            w = top[0]
            for record in product(*nodes):
                for good, (row_low, row_high) in self.data.get(record, {}).items():
                    base_ok = all(good[i] for i in top)
                    if not base_ok and not good[3]:
                        return None
                    if not base_ok:
                        v = row_high[w] + 1
                        lower[w] = v if lower[w] is None else max(lower[w], v)
                    elif not good[3]:
                        v = row_low[w] - 1
                        upper[w] = v if upper[w] is None else min(upper[w], v)
        return lower, upper


def _intervals(cuts, lo, hi):
    """Cut only at sorted boundaries that actually intersect this interval."""
    i = bisect_right(cuts, lo)
    while i < len(cuts) and cuts[i] <= hi:
        yield lo, cuts[i] - 1
        lo = cuts[i]
        i += 1
    yield lo, hi


def _rectangle(lows, highs):
    return tuple(tuple(0 if i == j else hi - lo for j, lo in enumerate(lows))
                 for i, hi in enumerate(highs))


def _history_cells(rows, sizes, bound):
    index = HistoryRangeIndex(rows)
    cuts = [sorted({v + shift for v in axis for shift in (0, 1)}) for axis in index.axes]
    max_price = max([bound, *(abs(p) for q, _ in rows for p in q)])
    absent = -max_price - bound - 2
    for mask in product(*[(False, True) if m else (False,) for m in sizes]):
        [xlo, xhi], [ylo, yhi], [zlo, zhi] = [
            (-bound, bound) if present else (absent, absent) for present in mask]
        for xl, xh in _intervals(cuts[0], xlo, xhi):
            for yl, yh in _intervals(cuts[1], ylo, yhi):
                box = _rectangle((0, xl, yl, zlo), (0, xh, yh, zhi))
                for dl, dh in _intervals(cuts[2], xl - yh, xh - yl):
                    x = max(xl, yl + dl)
                    bounds = index.bounds(x, x - dl)
                    if bounds is None:
                        continue
                    zone = _tighten(_tighten(box, 1, 2, dh), 2, 1, -dl)
                    lower, upper = bounds
                    for i in range(3):
                        if zone is not None and lower[i] is not None:
                            zone = _tighten(zone, i, 3, -lower[i])
                        if zone is not None and upper[i] is not None:
                            zone = _tighten(zone, 3, i, upper[i])
                    if zone is not None:
                        yield mask, zone


def _all_top_zone(zone, q, winners):
    w = winners[0]
    for j in range(4):
        if j != w:
            delta = q[j] - q[w]
            zone = _tighten(zone, j, w, delta - int(j not in winners))
            if j in winners and zone is not None:
                zone = _tighten(zone, w, j, -delta)
            if zone is None:
                break
    return zone


class ThreeTypePool:
    def __init__(self, bound, sizes, rows):
        self.bound, self.sizes = bound, sizes
        self.cells = list(_history_cells(rows, sizes, bound))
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
        factors = [self._factor(m, g, present, price if i == priced else None)
                   for i, (m, g, present) in enumerate(zip(self.sizes, good, mask), start=1)]
        return _integrate_product(zone, factors)

    def value(self, q):
        return sum(self._sum(part, mask, self.sizes, w, q[w])
                   for mask, zone in self.cells
                   for w, part in _winner_zones(zone, q, (True,) * 4) if w)

    def compatible_count(self, q, anchor_good, counts):
        total = 0
        for mask, zone in self.cells:
            for choices in product((False, True), repeat=4):
                winners = tuple(i for i, chosen in enumerate(choices) if chosen)
                if not winners or (choices[0] and not anchor_good):
                    continue
                if any(w and not mask[w - 1] for w in winners):
                    continue
                part = _all_top_zone(zone, q, winners)
                if part is not None:
                    good = tuple(g if choices[i + 1] else m for i, (m, g) in
                                 enumerate(zip(self.sizes, counts)))
                    total += self._sum(part, mask, good)
        return total


class ThreeTypeMarket:
    def __init__(self, n, radius, target, history):
        self.n, self.target, self.bound = n, target, radius - 1
        self.groups, records = compress_history(n, target, history)
        if len(self.groups) > 3:
            raise ValueError("more than three response types")
        self.padding = 3 - len(self.groups)
        self.sizes = tuple(len(g) for g in self.groups) + (0,) * self.padding
        self.pools = {}
        for side in (1, -1):
            rows = [(tuple(side * p for p in q) + (0,) * self.padding,
                     tuple(s == side for s in z) + (z[0] == side,) * self.padding)
                    for q, z in records]
            self.pools[side] = ThreeTypePool(self.bound, self.sizes, rows)

    def _signed(self, side, point):
        return (0, *(side * v for v in point), *((0,) * self.padding))

    def quote(self):
        if any(not pool.count for pool in self.pools.values()):
            raise ValueError("already decided or inconsistent")

        def objective(point):
            return sum(self.pools[-s].count * pool.value(self._signed(s, point))
                       for s, pool in self.pools.items())
        return _scaled_quote(self.n, self.bound, self.groups, objective)

    def followup_counts(self, price, labels):
        if any(price[j] != price[g[0]] for g in self.groups for j in g):
            raise ValueError("the last quote split an old group")
        point = tuple(price[g[0]] - price[self.target] for g in self.groups)
        result = []
        for s, pool in self.pools.items():
            good = tuple(sum(labels[j] == s for j in g) for g in self.groups)
            result.append(pool.compatible_count(self._signed(s, point), labels[self.target] == s,
                                                good + (0,) * self.padding))
        return tuple(result)


def _scan_bounds(rows, x, y):
    lo, hi = [None] * 3, [None] * 3
    for q, good in rows:
        scores = (0, x - q[1], y - q[2])
        winners = [i for i, v in enumerate(scores) if v == max(scores)]
        w, base_ok = winners[0], all(good[i] for i in winners)
        delta = q[3] - q[w]
        if not good[3] and not base_ok:
            return None
        if not base_ok:
            lo[w] = delta + 1 if lo[w] is None else max(lo[w], delta + 1)
        elif not good[3]:
            hi[w] = delta - 1 if hi[w] is None else min(hi[w], delta - 1)
    return lo, hi


def _checks():
    from demand_search import DemandSearch
    from symbolic_pool import SymbolicPool
    rng = Random(1733)
    indexed = pool_checks = updates = full_quotes = 0
    for mode in range(4):
        rows = []
        for _ in range(60):
            q = (0, *(rng.randrange(-10, 11) for _ in range(3)))
            good = [rng.choice((False, True)) for _ in range(4)]
            if mode == 0:
                good[3] = True
            elif mode == 1:
                good[:3] = [True] * 3
            elif mode == 2 and not good[3]:
                good[:3] = [True] * 3
            rows.append((q, tuple(good)))
        index = HistoryRangeIndex(rows)
        for _ in range(100):
            x, y = rng.randrange(-10, 11), rng.randrange(-10, 11)
            assert index.bounds(x, y) == _scan_bounds(rows, x, y)
            indexed += 1

    for n in range(4, 8):
        for radius in (2, 3):
            for sample in range(6):
                t = sample % n
                hidden = [[j for j in range(n) if j != t and j % 3 == k] for k in range(3)]
                history = []
                for _ in range(sample % 5):
                    old, _ = compress_history(n, t, history)
                    p, z = [0] * n, [rng.choice((-1, 1))] * n
                    for group in old:
                        v = rng.randrange(1 - radius, radius)
                        for j in group:
                            p[j] = v
                    for group in hidden:
                        v = rng.choice((-1, 1))
                        for j in group:
                            z[j] = v
                    history.append((tuple(p), tuple(z)))
                market = ThreeTypeMarket(n, radius, t, history)
                point = tuple(rng.randrange(1 - radius, radius) for _ in market.groups)
                price = [0] * n
                for v, group in zip(point, market.groups):
                    for j in group:
                        price[j] = v
                fresh = tuple(rng.choice((-1, 1)) for _ in range(n))
                counts = market.followup_counts(price, fresh)
                for s, count in zip((1, -1), counts):
                    expected = SymbolicPool(radius, s, t, n, history).evaluate(price)
                    pool = market.pools[s]
                    assert (pool.count, pool.value(market._signed(s, point))) == expected
                    pool_checks += 1
                    updated = SymbolicPool(radius, s, t, n, [*history, (tuple(price), fresh)])
                    assert count == updated.count
                    updates += 1

    record = [((0,) * 5, (1, 1, 1, -1, -1))]
    p = DemandSearch(5, 2, record, (0,)).quote()
    for fresh in ((-1, 1, 1, 1, -1), (-1, 1, 1, -1, 1)):
        history = [*record, (p, fresh)]
        market = ThreeTypeMarket(5, 2, 0, history)
        assert len(market.groups) == 3 and market.quote() == DemandSearch(5, 2, history, (0,)).quote()
        full_quotes += 1
    real = [((0,) * 5, (1, 1, -1, -1, -1)),
            ((0, 707, -1210, -1210, -1210), (-1, -1, 1, 1, -1))]
    third = ThreeTypeMarket(5, 4096, 0, real).quote()
    assert third == (0, 437, -411, -411, -1724)
    print("Indexed extrema versus scanning 60 rows:", indexed)
    print("Side count and utility comparisons:", pool_checks, "; split-reply side counts:", updates)
    print("Three-type canonical prices versus support enumeration:", full_quotes)
    print("Real-LP third price at R = 4096:", third)


if __name__ == "__main__":
    _checks()
