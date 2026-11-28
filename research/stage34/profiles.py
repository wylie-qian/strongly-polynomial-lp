"""Exact maximum compatible support for actual quotes moving two groups."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage31.catalog import certificate
from research.stage31.decoder import LayeredMotherChart, Restart, check_chart, exact_labels


class TwoGroupProfiles:
    def __init__(self, base, groups):
        self.base = tuple(base)
        self.groups = tuple(groups)
        assert len(self.base) == len(self.groups) and set(self.groups) <= {0, 1}
        assert all(isinstance(p, int) for p in self.base)
        self.slots = tuple(tuple(i for i, g in enumerate(self.groups) if g == j) for j in (0, 1))
        self.worst = {h: [None]*len(self.base) for h in (-1, 1)}
        self.quotes = 0

    def observe(self, price, labels):
        """Use only a successful quote with an exact common displacement per group."""
        assert len(price) == len(labels) == len(self.base)
        assert all(h in (-1, 1) for h in labels)
        assert all(isinstance(p, int) for p in price)
        shifts = [None, None]
        for p, x, g in zip(price, self.base, self.groups, strict=True):
            shift = p-x
            if shifts[g] is not None and shift != shifts[g]:
                return False
            shifts[g] = shift
        for i, (label, g) in enumerate(zip(labels, self.groups, strict=True)):
            h = -label
            shift = h*((shifts[1-g] or 0) - shifts[g])
            previous = self.worst[h][i]
            self.worst[h][i] = shift if previous is None else max(previous, shift)
        self.quotes += 1
        return True

    def maximum_demands(self, h, radius):
        """Return one demand assignment attaining the union of compatible supports."""
        assert h in (-1, 1) and isinstance(radius, int) and radius >= 1
        shift = tuple(h*x for x in self.base)
        low = tuple(1-x for x in shift)
        high = tuple(radius-x for x in shift)
        wrong = self.worst[h]
        recovered = [0]*len(shift)

        def merge(winners, maxima):
            for i, g in enumerate(self.groups):
                largest = maxima[g]
                if largest is None or low[i] > largest:
                    continue
                if i == winners[g]:
                    recovered[i] = max(recovered[i], largest+shift[i])
                    continue
                other = maxima[1-g]
                safe = (wrong[i] is None or low[i]+3 <= largest
                        or (other is not None and low[i]+3+wrong[i] <= other))
                if safe:
                    recovered[i] = max(recovered[i], 1)

        for g in (0, 1):
            for i in self.slots[g]:
                if wrong[i] is None:
                    winners, maxima = [None, None], [None, None]
                    winners[g], maxima[g] = i, high[i]
                    merge(winners, maxima)

        for i, j in product(*self.slots):
            lower_gap = 3+wrong[i] if wrong[i] is not None else None
            upper_gap = -3-wrong[j] if wrong[j] is not None else None
            if lower_gap is not None and upper_gap is not None and lower_gap > upper_gap:
                continue
            a0 = min(high[i], high[j]-lower_gap) if lower_gap is not None else high[i]
            a1 = min(high[j], high[i]+upper_gap) if upper_gap is not None else high[j]
            if a0 >= low[i] and a1 >= low[j]:
                merge((i, j), (a0, a1))
        return tuple(recovered)

    def certified_sides(self, radius):
        plus, minus = (self.maximum_demands(h, radius) for h in (1, -1))
        return tuple(int(bool(a))-int(bool(b)) for a, b in zip(plus, minus, strict=True))


def compatible(demands, h, history):
    support = tuple(i for i, a in enumerate(demands) if a)
    if not support:
        return True
    for price, labels in history:
        scores = tuple(demands[i]-h*price[i] for i in support)
        largest = max(scores)
        if any(labels[i] != h and largest-d < 3 for i, d in zip(support, scores, strict=True)):
            return False
    return True


def check_exhaustive():
    rng = Random(3402)
    stats = Counter()
    for _ in range(170):
        n, radius = rng.randrange(1, 6), rng.randrange(1, 5)
        x = tuple(rng.randrange(-5, 6) for _ in range(n))
        groups = tuple(rng.randrange(2) for _ in x)
        archive = TwoGroupProfiles(x, groups)
        history = []
        for _ in range(rng.randrange(7)):
            t = (rng.randrange(-6, 7), rng.randrange(-6, 7))
            quote = tuple(a+t[g] for a, g in zip(x, groups, strict=True))
            labels = tuple(rng.choice((-1, 1)) for _ in x)
            assert archive.observe(quote, labels)
            history.append((quote, labels))
        for h in (-1, 1):
            expected = set()
            for demands in product(range(radius+1), repeat=n):
                if compatible(demands, h, history):
                    expected.update(i for i, a in enumerate(demands) if a)
                    stats['compatible_demands'] += 1
                stats['enumerated_demands'] += 1
            found = archive.maximum_demands(h, radius)
            assert all(0 <= w <= radius for w in found)
            assert compatible(found, h, history)
            assert {i for i, a in enumerate(found) if a} == expected
            stats.update(sides_checked=1, empty_support=not expected,
                         populated_groups=len(set(groups)))

    wide = 1 << 4096
    archive = TwoGroupProfiles((wide, -wide, 3*wide, -3*wide), (0, 1, 0, 1))
    good = (wide+17, -wide-29, 3*wide+17, -3*wide-29)
    assert archive.observe(good, (1, -1, -1, 1))
    snapshot = {h: tuple(values) for h, values in archive.worst.items()}
    assert not archive.observe((*good[:-1], good[-1]+1), (1, 1, 1, 1))
    assert archive.quotes == 1 and snapshot == {h: tuple(values) for h, values in archive.worst.items()}
    for h in (-1, 1):
        expected = {i for demand in product(range(4), repeat=4)
                    if compatible(demand, h, ((good, (1, -1, -1, 1)),))
                    for i, a in enumerate(demand) if a}
        got = archive.maximum_demands(h, 3)
        assert {i for i, a in enumerate(got) if a} == expected
        assert compatible(got, h, ((good, (1, -1, -1, 1)),))
    closed = TwoGroupProfiles((0, 0), (0, 1))
    assert closed.observe((0, 0), (1, -1))
    assert closed.maximum_demands(1, 3) == (3, 0)
    assert closed.maximum_demands(1, 4) == (4, 1)
    return dict(stats, wide_integer_bits=max(abs(v).bit_length() for v in good),
                rejected_off_profile=1, exact_three_grid_boundary=2)


def check_real_lp():
    results = []
    for side in (-1, 1):
        exponent = 180
        tiny = F(1, 1 << exponent)
        radius = 4*exponent
        rhs = (1, side*tiny, side*tiny)
        chart = LayeredMotherChart(((*rhs, F(1)),), (3,), test_height=512)
        groups = (0, 1, 1, 0)
        archive = TwoGroupProfiles((0,)*4, groups)
        old_history = []
        for t in (0, -radius, radius, exponent-1, exponent+1):
            price = (t, 0, 0, t)
            assert max(map(abs, price)) <= radius
            while True:
                try:
                    reply = chart.reply(price)
                except Restart:
                    # A rejected attempt contributes no labels to the archive.
                    assert archive.quotes == 0
                else:
                    break
            check_chart(chart, reply, chart.scales)
            check_chart(chart, reply, tuple(F(2)**(-p) for p in price))
            labels = exact_labels(reply[0], reply[2], chart.eps)
            assert archive.observe(price, labels)
            old_history.append((price, labels))
            if t in (0, -radius, radius):
                assert all(archive.maximum_demands(h, radius)[3] >= 1 for h in (-1, 1))
                assert archive.certified_sides(radius) == (0,)*4
            else:
                assert labels == (side,)*4
        assert chart.decoded[(1,)] == -exponent and chart.learned == [(1,)]
        truth, opposite = (archive.maximum_demands(h, radius) for h in (side, -side))
        assert all(truth) and compatible(truth, side, old_history)
        assert opposite == (0,)*4
        assert archive.certified_sides(radius) == (side,)*4
        result = certificate([[], [], []], rhs, 0, 16)
        assert result.side == side
        if side == 1:
            assert result.certificate == () and min(rhs) >= 0
        else:
            assert min(result.certificate) >= 0
            assert sum(a*b for a, b in zip(result.certificate, rhs, strict=True)) == -1
        results.append({'side': side, 'learned_exponent': exponent, 'accepted_quotes': archive.quotes,
                        'extreme_displacements_ambiguous': True, 'excluded_coordinates': len(opposite),
                        'endpoint_displacements': [exponent-1, exponent+1], 'physical_radius': radius})
    return results


if __name__ == '__main__':
    print(json.dumps({'exhaustive': check_exhaustive(), 'real_lp': check_real_lp()}, sort_keys=True))
