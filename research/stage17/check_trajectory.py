"""Exact canonical pricing for early trajectories and for two response types."""

from collections import Counter, defaultdict
from functools import lru_cache
from heapq import heappop, heappush
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys


def _newton_coefficients(values):
    coefficients = []
    while values:
        coefficients.append(values[0])
        values = [b - a for a, b in zip(values, values[1:])]
    return coefficients


def _newton_value(coefficients, n, order=0):
    """Sum c_k binom(n,k+order), for order zero or one and integral n."""
    binomial = 1 if order == 0 else n
    value = 0
    for k, coefficient in enumerate(coefficients, start=order):
        value += coefficient * binomial
        binomial = binomial * (n - k) // (k + 1)
    return value


def _sum_polynomial(function, lo, hi, degree):
    length = hi - lo + 1
    values = [function(lo + j) for j in range(min(length, degree + 1))]
    if length <= degree + 1:
        return sum(values)
    return _newton_value(_newton_coefficients(values), length, order=1)


class MaximumWeight:
    """Weight of one group maximum, restricted to its absent or present part."""

    def __init__(self, size, bound, absent_value, present):
        self.size, self.bound, self.present = size, bound, present
        self.lo, self.hi = (-bound, bound) if present else (absent_value, absent_value)
        if present:
            # First moments at consecutive y from -bound-1 through -bound+size.
            prefix = [0]
            for n in range(1, size + 2):
                y = n - bound - 1
                prefix.append(prefix[-1] + y * self.mass(y))
            self.moment_differences = _newton_coefficients(prefix)

    def mass(self, y):
        return (y + self.bound + 2)**self.size - (y + self.bound + 1)**self.size if self.present else 1

    def prefix(self, y, first):
        if not self.present:
            return (self.lo if first else 1) if y >= self.lo else 0
        n = y + self.bound + 1
        if first:
            return _newton_value(self.moment_differences, n)
        return (n + 1)**self.size - 1


class CompatibleMaximum:
    """Mass of an old group when every maximizer must have today's good label."""

    def __init__(self, axis, good):
        self.axis, self.size, self.good = axis, axis.size, good
        if axis.present:
            prefix = [0]
            for n in range(1, self.size + 1):
                y = n - axis.bound - 1
                prefix.append(prefix[-1] + self.mass(y))
            self.differences = _newton_coefficients(prefix)

    def mass(self, y):
        if not self.axis.present:
            return 1
        below = y + self.axis.bound + 1
        return ((below + 1)**self.good - below**self.good) * below**(self.size - self.good)

    def prefix(self, y, first):
        assert not first
        if not self.axis.present:
            return self.axis.prefix(y, False)
        return _newton_value(self.differences, y + self.axis.bound + 1)


def _line_value(line, x):
    return line[0] * x + line[1]


def _segments(lo, hi, lines):
    """Cut at changes of order among lines of slopes 0 or 1, preserving ties."""
    points = {lo, hi + 1}
    for (slope, offset), (other, intercept) in combinations(lines, 2):
        if slope != other:
            cross = (intercept - offset) // (slope - other)
            for q in (cross, cross + 1):
                if lo < q <= hi:
                    points.add(q)
    points = sorted(points)
    return zip(points, (x - 1 for x in points[1:]))


def _row_bound(row, x):
    # The anchor has score zero. Compare it with the first group before Y.
    u, v, anchor_good, x_good, y_good = row
    if x < u:
        slope, intercept, base_good = 0, 0, anchor_good
    elif x > u:
        slope, intercept, base_good = 1, -u, x_good
    else:
        slope, intercept, base_good = 0, 0, anchor_good and x_good
    if y_good:
        return None if base_good else ("low", slope, v + intercept + 1)
    return ("high", slope, v + intercept - 1) if base_good else ("empty",)


class Bounds:
    def __init__(self):
        self.frequency = Counter()
        self.queues = defaultdict(list)

    def change(self, item, increment):
        if item is None:
            return
        self.frequency[item] += increment
        if len(item) == 3 and increment == 1:
            kind, slope, value = item
            heappush(self.queues[kind, slope], -value if kind == "low" else value)

    def lines(self, kind):
        result = []
        for slope in (0, 1):
            queue = self.queues[kind, slope]
            while queue:
                value = -queue[0] if kind == "low" else queue[0]
                if self.frequency[kind, slope, value]:
                    result.append((slope, value))
                    break
                heappop(queue)
        return result


def _history_strips(rows, xaxis, yaxis):
    """Return vertical integer strips with affine lower and upper Y bounds."""
    events = defaultdict(list)
    old, bounds = [], Bounds()
    for index, row in enumerate(rows):
        item = _row_bound(row, xaxis.lo)
        old.append(item)
        bounds.change(item, 1)
        for q in (row[0], row[0] + 1):
            if xaxis.lo < q <= xaxis.hi:
                events[q].append(index)
    points = sorted({xaxis.lo, xaxis.hi + 1, *events})
    for lo, end in zip(points, points[1:]):
        for index in events[lo]:
            bounds.change(old[index], -1)
            old[index] = _row_bound(rows[index], lo)
            bounds.change(old[index], 1)
        if bounds.frequency["empty",]:
            continue
        lows = [(0, yaxis.lo), *bounds.lines("low")]
        highs = [(0, yaxis.hi), *bounds.lines("high")]
        for a, b in _segments(lo, end - 1, lows + highs):
            lower = max(lows, key=lambda line: _line_value(line, a))
            upper = min(highs, key=lambda line: _line_value(line, a))
            if _line_value(lower, a) <= _line_value(upper, a):
                yield a, b, lower, upper


def _integral(xaxis, yaxis, lo, hi, low, high, affine, use_y=False):
    def evaluate(x):
        bottom, top = _line_value(low, x) - 1, _line_value(high, x)
        mass = yaxis.prefix(top, False) - yaxis.prefix(bottom, False)
        subtotal = _line_value(affine, x) * mass
        if use_y:
            subtotal += yaxis.prefix(top, True) - yaxis.prefix(bottom, True)
        return xaxis.mass(x) * subtotal

    return _sum_polynomial(evaluate, lo, hi, xaxis.size + yaxis.size + 1)


class StripPool:
    def __init__(self, bound, absent, sizes, side, history):
        self.side = side
        rows = [(side * u, side * v, a == side, x == side, y == side)
                for u, v, a, x, y in history]
        axes = [[MaximumWeight(m, bound, absent, present)
                 for present in ((False, True) if m else (False,))] for m in sizes]
        self.cells = [(x, y, *cell) for x, y in product(*axes)
                      for cell in _history_strips(rows, x, y)]
        self.count = sum(_integral(x, y, a, b, low, high, (0, 1))
                         for x, y, a, b, low, high in self.cells)

    def value(self, prices):
        u, v = (self.side * p for p in prices)
        total = 0
        for x, y, lo, hi, lower, upper in self.cells:
            for a, b in _segments(lo, hi, [(0, 0), (1, -u)]):
                base = (0, 0) if a <= u else (1, -u)
                cut = (base[0], base[1] + v)
                above = (cut[0], cut[1] + 1)
                for c, d in _segments(a, b, [lower, upper, cut, above]):
                    bottom, top = _line_value(lower, c), _line_value(upper, c)
                    if bottom <= _line_value(cut, c):
                        stop = upper if top <= _line_value(cut, c) else cut
                        total += _integral(x, y, c, d, lower, stop, base)
                    if _line_value(above, c) <= top:
                        start = lower if bottom >= _line_value(above, c) else above
                        total += _integral(x, y, c, d, start, upper, (0, -v), use_y=True)
        return total

    def compatible_count(self, prices, anchor_good, good_counts):
        """Filter one new answer even when it splits each of the two old types."""
        u, v = (self.side * p for p in prices)

        @lru_cache(maxsize=None)
        def compatible(axis, good):
            return axis if good == axis.size else CompatibleMaximum(axis, good)

        total = 0
        for x, y, lo, hi, lower, upper in self.cells:
            y_good = compatible(y, good_counts[1])
            for a, b in _segments(lo, hi, [(0, 0), (1, -u)]):
                base = (0, 0) if a <= u else (1, -u)
                base_ok = a > u or anchor_good
                x_good = compatible(x, good_counts[0]) if a >= u else x
                tie = (base[0], base[1] + v)
                below = (tie[0], tie[1] - 1)
                above = (tie[0], tie[1] + 1)
                for c, d in _segments(a, b, [lower, upper, below, tie, above]):
                    bands = [(x, y_good, (lower, above), (upper,))]
                    if base_ok:
                        bands.extend(((x_good, y, (lower,), (upper, below)),
                                      (x_good, y_good, (lower, tie), (upper, tie))))
                    for xweight, yweight, lows, highs in bands:
                        bottom = max(lows, key=lambda line: _line_value(line, c))
                        top = min(highs, key=lambda line: _line_value(line, c))
                        if _line_value(bottom, c) <= _line_value(top, c):
                            total += _integral(xweight, yweight, c, d, bottom, top, (0, 1))
        return total


def _groups(n, target, history):
    groups = []
    for j in range(n):
        if j == target:
            continue
        for group in groups:
            if all(z[j] == z[group[0]] for _, z in history):
                group.append(j)
                break
        else:
            groups.append([j])
            if len(groups) > 2:
                raise ValueError("more than two non-anchor response histories")
    return groups


def _scaled_quote(n, bound, groups, objective):
    size = len(groups)

    @lru_cache(maxsize=None)
    def key(point):
        return objective(point), point

    center = (0,) * size
    step = 1 << max(0, bound.bit_length() - 1)
    while step:
        neighborhoods = [[v + step * j for j in range(-size, size + 1)
                          if abs(v + step * j) <= bound] for v in center]
        center = min(product(*neighborhoods), key=key)
        step //= 2
    full = [0] * n
    for value, group in zip(center, groups):
        for j in group:
            full[j] = value
    return tuple(full)


class TwoTypeMarket:
    def __init__(self, n, radius, target, history):
        self.n, self.target, self.bound = n, target, radius - 1
        self.groups = _groups(n, target, history)
        records = []
        largest_price = self.bound
        for p, z in history:
            coordinates = []
            for group in self.groups:
                j = group[0]
                if any(p[i] != p[j] for i in group):
                    raise ValueError("historical quote split an exchangeable group")
                coordinates.append((p[j] - p[target], z[j]))
            coordinates.extend([(0, z[target])] * (2 - len(coordinates)))
            (u, x), (v, y) = coordinates
            largest_price = max(largest_price, abs(u), abs(v))
            records.append((u, v, z[target], x, y))
        absent = -largest_price - self.bound - 2
        sizes = [len(g) for g in self.groups] + [0] * (2 - len(self.groups))
        self.plus, self.minus = [StripPool(self.bound, absent, sizes, s, records)
                                 for s in (1, -1)]

    def quote(self):
        if not self.plus.count or not self.minus.count:
            raise ValueError("already decided or inconsistent")

        def objective(point):
            coords = (*point, *((0,) * (2 - len(self.groups))))
            return self.minus.count * self.plus.value(coords) + self.plus.count * self.minus.value(coords)
        return _scaled_quote(self.n, self.bound, self.groups, objective)

    def followup_counts(self, price, labels):
        if any(price[j] != price[g[0]] for g in self.groups for j in g):
            raise ValueError("the last quote split an old group")
        p = tuple(price[g[0]] - price[self.target] for g in self.groups)
        p += (0,) * (2 - len(p))
        counts = []
        for side, pool in ((1, self.plus), (-1, self.minus)):
            good = tuple(sum(labels[j] == side for j in g) for g in self.groups)
            good += (0,) * (2 - len(good))
            counts.append(pool.compatible_count(p, labels[self.target] == side, good))
        return tuple(counts)


# Stage 16's closed integer difference zones and their disjoint projections.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "stage16"))
from symbolic_pool import _box, _fibers, _tighten


def _integrate_product(zone, polynomials):
    """One univariate factor per free coordinate, represented by forward differences."""
    r = len(zone) - 1
    if not r:
        return 1
    total = 0
    for lower, upper, projection in _fibers(zone):
        # If P(x)=sum c_j binom(x,j), the discrete primitive at y is
        # sum c_j binom(y+1,j+1). Each endpoint depends on only one variable.
        endpoints = ((upper, zone[r][upper] + 1, 1), (lower, -zone[lower][r], -1))
        for parent, shift, sign in endpoints:
            if not parent:
                constant = _newton_value(polynomials[-1], shift, order=1)
                if constant:
                    total += sign * constant * _integrate_product(projection, polynomials[:-1])
            else:
                base = polynomials[parent - 1]
                degree = len(base) + len(polynomials[-1]) - 1
                values = [_newton_value(base, i) *
                          _newton_value(polynomials[-1], i + shift, order=1)
                          for i in range(degree + 1)]
                if any(values):
                    smaller = list(polynomials[:-1])
                    smaller[parent - 1] = _newton_coefficients(values)
                    total += sign * _integrate_product(projection, smaller)
    return total


def _upper_regions(zone, lines, bound):
    """Choose the first minimum upper bound, then split off the absence-only case."""
    lines = list(dict.fromkeys([(0, bound), *lines]))
    for order, (j, offset) in enumerate(lines):
        part = zone
        for index, (i, shift) in enumerate(lines):
            part = _tighten(part, j, i, shift - offset - int(index < order))
            if part is None:
                break
        if part is None:
            continue
        below = _tighten(part, j, 0, -bound - 1 - offset)
        if below is not None:
            yield below, None
        inside = _tighten(part, 0, j, bound + offset)
        if inside is not None:
            yield inside, (j, offset + bound + 2)


def winner_value(bound, sizes, observations, with_peak):
    """Integrate only group maxima selected by a historical or trial quote."""
    total = 0
    for winners in product(*(tuple(i for i, sign in enumerate(good) if sign)
                             for _, good in observations)):
        retained = (0, *sorted(set(winners) - {0}))
        local = {j: i for i, j in enumerate(retained)}
        zone = _box(len(retained), bound)
        uppers = {j: [] for j in range(1, len(sizes)) if j not in local}
        for w, (q, good) in zip(winners, observations):
            for j in range(len(sizes)):
                if j == w:
                    continue
                rhs = q[j] - q[w] - int(not good[j] or j < w)
                if j in local:
                    zone = _tighten(zone, local[j], local[w], rhs)
                    if zone is None:
                        break
                else:
                    uppers[j].append((local[w], rhs))
            if zone is None:
                break
        if zone is None:
            continue
        cells = [(zone, ())]
        for j, lines in uppers.items():
            next_cells = []
            for cell, factors in cells:
                for part, term in _upper_regions(cell, lines, bound):
                    new = factors if term is None else (*factors, (*term, sizes[j]))
                    next_cells.append((part, new))
            cells = next_cells
        for cell, factors in cells:
            constant = 1
            polynomials = []
            group_factors = defaultdict(list)
            for k, shift, size in factors:
                if k:
                    group_factors[k].append((shift, size))
                else:
                    constant *= shift**size
            w = winners[-1] if with_peak else None
            if w == 0:
                constant *= -observations[-1][0][w]
            if not constant:
                continue
            for k, j in enumerate(retained[1:], start=1):
                degree = sizes[j] + sum(size for _, size in group_factors[k]) + int(j == w)
                values = []
                for x in range(degree + 1):
                    v = (x + bound + 2)**sizes[j] - (x + bound + 1)**sizes[j]
                    for shift, size in group_factors[k]:
                        v *= (x + shift)**size
                    if j == w:
                        v *= x - observations[-1][0][w]
                    values.append(v)
                polynomials.append(_newton_coefficients(values))
            total += constant * _integrate_product(cell, polynomials)
    return total


def compress_history(n, target, history):
    codes = [tuple(z[j] for _, z in history) for j in range(n)]
    groups = []
    for j in range(n):
        if j != target:
            for group in groups:
                if codes[group[0]] == codes[j]:
                    group.append(j)
                    break
            else:
                groups.append([j])
    indices = (target, *(group[0] for group in groups))
    for p, _ in history:
        if any(p[j] != p[group[0]] for group in groups for j in group):
            raise ValueError("nonuniform historical prices")
    return (groups, [(tuple(p[j] - p[target] for j in indices),
                      tuple(z[j] for j in indices)) for p, z in history])


class PrefixMarket:
    """A reference quote from an arbitrary prefix, compressed by its winners."""

    def __init__(self, n, radius, target, history):
        self.n, self.bound = n, radius - 1
        self.groups, record = compress_history(n, target, history)
        self.sizes = (0, *(len(g) for g in self.groups))
        self.rows = {}
        self.count = {}
        for side in (1, -1):
            rows = [(tuple(side * x for x in p), tuple(label == side for label in z))
                    for p, z in record]
            self.rows[side] = rows
            self.count[side] = winner_value(self.bound, self.sizes, rows, False)

    def quote(self):
        if not all(self.count.values()):
            raise ValueError("already decided or inconsistent")

        def objective(point):
            value = 0
            for side in (1, -1):
                q = (0, *(side * x for x in point))
                trial = (q, (True,) * len(q))
                value += self.count[-side] * winner_value(
                    self.bound, self.sizes, [*self.rows[side], trial], True)
            return value

        return _scaled_quote(self.n, self.bound, self.groups, objective)


def _checks():
    from demand_search import DemandSearch
    from symbolic_pool import SymbolicPool
    rng = Random(1701)
    follow_rng = Random(1717)
    comparisons = quotes = winner_checks = followups = 0
    for n in range(1, 6):
        for radius in (1, 2, 3):
            t = (n - 1) // 2
            groups = ([j for j in range(n) if j != t and j % 2 == 0],
                      [j for j in range(n) if j != t and j % 2 == 1])
            for trial in range(8):
                history = []
                for _ in range(trial % 4):
                    z = [rng.choice((-1, 1))] * n
                    past = [tuple(row[j] for _, row in history) for j in range(n)]
                    prices = {c: rng.randrange(-radius, radius + 1) for c in sorted(set(past))}
                    p = tuple(0 if j == t else prices[c] for j, c in enumerate(past))
                    for group in groups:
                        label = rng.choice((-1, 1))
                        for j in group:
                            z[j] = label
                    history.append((p, tuple(z)))
                refined, _ = compress_history(n, t, history)
                grouped = TwoTypeMarket(n, radius, t, history)
                reference = DemandSearch(n, radius, history, (t,))
                for side, pool in ((1, grouped.plus), (-1, grouped.minus)):
                    explicit = reference.pools[t][0 if side == 1 else 1]
                    assert pool.count == explicit.count
                    for _ in range(3):
                        point = [rng.randrange(1 - radius, radius) for _ in refined]
                        full = [0] * n
                        for value, group in zip(point, refined):
                            for j in group:
                                full[j] = value
                        coords = (*point, *((0,) * (2 - len(point))))
                        assert pool.value(coords) == explicit.evaluate(full)[1]
                        comparisons += 1
                if grouped.plus.count and grouped.minus.count and n <= 4 and trial < 3:
                    assert grouped.quote() == reference.quote()
                    quotes += 1
                fresh = tuple(follow_rng.choice((-1, 1)) for _ in range(n))
                next_price = [0] * n
                for group in refined:
                    p = follow_rng.randrange(1 - radius, radius)
                    for j in group:
                        next_price[j] = p
                counts = grouped.followup_counts(next_price, fresh)
                next_record = [*history, (tuple(next_price), fresh)]
                for count, side in zip(counts, (1, -1)):
                    assert count == SymbolicPool(radius, side, t, n, next_record).count
                    followups += 1

    for n in range(2, 8):
        radius = 3
        for sample in range(10):
            t = sample % n
            history = []
            for _ in range(sample % 4):
                past_labels = [tuple(z[j] for _, z in history) for j in range(n)]
                prices = {c: rng.randrange(-3, 4) for c in sorted(set(past_labels))}
                p = tuple(0 if j == t else prices[c] for j, c in enumerate(past_labels))
                history.append((p, tuple(rng.choice((-1, 1)) for _ in range(n))))
            groups, record = compress_history(n, t, history)
            sizes = (0, *(len(group) for group in groups))
            r = (0, *(rng.randrange(-3, 4) for _ in groups))
            full = [0] * n
            for p, group in zip(r[1:], groups):
                for j in group:
                    full[j] = p
            for side in (1, -1):
                rows = [(tuple(side * x for x in p), tuple(label == side for label in z))
                        for p, z in record]
                cost = (tuple(side * x for x in r), (True,) * len(r))
                expected = SymbolicPool(radius, side, t, n, history).evaluate(full)
                assert (winner_value(radius - 1, sizes, rows, False),
                        winner_value(radius - 1, sizes, [*rows, cost], True)) == expected
                winner_checks += 1

    history = [((0,) * 5, (1, 1, 1, -1, -1))]
    second = DemandSearch(5, 2, history, (0,)).quote()
    branching_quotes = 0
    for labels in ((-1, 1, 1, 1, -1), (-1, 1, 1, -1, 1), (-1, 1, -1, 1, -1)):
        record = [*history, (second, labels)]
        prefix = PrefixMarket(5, 2, 0, record)
        assert len(prefix.groups) in (3, 4)
        assert prefix.quote() == DemandSearch(5, 2, record, (0,)).quote()
        branching_quotes += 1
    print("Two-type utility comparisons:", comparisons, "; exact canonical quotes:", quotes)
    print("Winner-coordinate count and utility comparisons:", winner_checks)
    print("Third quotes with three or four groups:", branching_quotes)
    print("New-answer side counts, allowing both old groups to split:", followups)


if __name__ == "__main__":
    _checks()
    signs = (1, 1, -1, -1, -1)
    for radius in (4096, 2**40):
        market = TwoTypeMarket(5, radius, 0, [((0,) * 5, signs)])
        p = market.quote()
        assert p[2] == p[3] == p[4] and max(p[:2]) - p[2] > 16
        # Exact ideal scores for the two disjoint (1, 2^-8) rays. A gap at
        # least four separates the active slot in the real rounded label box.
        for s, j in ((0, 2), (1, 3)):
            if p[s] == max(p[:2]):
                assert -8 - p[j] > -p[s] + 4
        print("Real-LP second quote at R =", radius, ":", p)
        if radius == 4096:
            assert all(-8 - p[j] > -p[s] + 4 for s, j in ((0, 2), (1, 3)))
            next_labels = (-1, -1, 1, 1, -1)
            replies = [((0,) * 5, signs), (p, next_labels)]
            third_market = PrefixMarket(5, radius, 0, replies)
            assert market.followup_counts(p, next_labels) == (
                third_market.count[1], third_market.count[-1])
            third = third_market.quote()
            assert third == (0, 437, -411, -411, -1724)
            print("Real-LP third quote at R =", radius, ":", third)
