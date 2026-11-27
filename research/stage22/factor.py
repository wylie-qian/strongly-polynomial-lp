"""Small exact checks for thin slices, positive DBM volumes and half-sum gaps."""

from bisect import bisect_left, bisect_right
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial
from pathlib import Path
from random import Random
import sys


def components(n, edges):
    parent = list(range(n))

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    for i, j, _ in edges:
        i, j = root(i), root(j)
        if i == j:
            return None
        parent[i] = j
    return tuple(root(i) for i in range(n))


def potentials(n, tree):
    neighbors = [[] for _ in range(n)]
    for i, j, b in tree:
        neighbors[i].append((j, -b))
        neighbors[j].append((i, b))
    values = {0: 0}
    stack = [0]
    while stack:
        i = stack.pop()
        for j, delta in neighbors[i]:
            if j not in values:
                values[j] = values[i] + delta
                stack.append(j)
    return tuple(values[i] for i in range(n))


def slack(point, edge):
    i, j, b = edge
    return b - point[i] + point[j]


class DBM:
    def __init__(self, n, rows):
        self.n = n
        self.rows = tuple(rows)
        self.thick = 0
        self.thin = 0

    @lru_cache(None)
    def vertices(self, forest):
        need = self.n - 1 - len(forest)
        found = set()
        for extra in combinations(self.rows, need):
            tree = forest + extra
            if components(self.n, tree) is None:
                continue
            point = potentials(self.n, tree)
            if all(slack(point, e) >= 0 for e in self.rows):
                found.add(point)
        return tuple(sorted(found))

    def free_rows(self, forest):
        ids = components(self.n, forest)
        return [e for e in self.rows if ids[e[0]] != ids[e[1]]]

    @lru_cache(None)
    def volume(self, forest):
        points = self.vertices(forest)
        if not points:
            return Fraction(0)
        d = self.n - 1 - len(forest)
        if not d:
            return Fraction(1)
        rows = self.free_rows(forest)
        if any(all(slack(v, e) == 0 for v in points) for e in rows):
            return Fraction(0)
        apex = points[0]
        faces = set()
        total = Fraction(0)
        for e in rows:
            height = slack(apex, e)
            if height == 0:
                continue
            face = tuple(i for i, v in enumerate(points) if slack(v, e) == 0)
            if face and face not in faces:
                faces.add(face)
                total += height * self.volume(forest + (e,)) / d
        return total

    def count_bounds(self, cutoff, forest=()):
        points = self.vertices(forest)
        if not points:
            return Fraction(0), Fraction(0)
        d = self.n - 1 - len(forest)
        if not d:
            return Fraction(1), Fraction(1)
        rows = self.free_rows(forest)
        for i, j, b in rows:
            e = (i, j, b)
            width = max(slack(v, e) for v in points)
            if width < cutoff:
                self.thin += 1
                bounds = [self.count_bounds(cutoff, forest + ((i, j, b - u),))
                          for u in range(width + 1)]
                return tuple(sum(side) for side in zip(*bounds))
        self.thick += 1
        ratio = Fraction(len(rows), cutoff)
        volume = self.volume(forest)
        return (max(0, 1 - ratio) ** d * volume,
                (1 + ratio) ** d * volume)


def box(lo, hi):
    return [(i, 0, right) for i, right in enumerate(hi, 1)] + [
        (0, i, -left) for i, left in enumerate(lo, 1)]


def check_shapes():
    rng = Random(2241)
    exact_counts = 0
    thick = thin = 0
    for d in (2, 3):
        for sample in range(18):
            lengths = [rng.randint(2, 8) for _ in range(d)]
            rows = box([0] * d, lengths)
            if sample % 3 == 0:
                rows += [(1, 2, 0), (2, 1, 0), (1, 2, 0)]
            elif sample % 3 == 1:
                rows += [(1, 2, rng.randint(-8, 8))]
            else:
                rows += [(i, i - 1, rng.randint(-2, 3)) for i in range(2, d + 1)]
            model = DBM(d + 1, rows)
            low, high = model.count_bounds(12)
            count = sum(all(slack((0, *pt), e) >= 0 for e in rows)
                        for pt in product(*(range(x + 1) for x in lengths)))
            assert low == count == high
            exact_counts += 1
            thin += model.thin
        # Integral alcove, box, and translated alcove with large cancellation.
        for shift in (0, 2**270 + 129):
            width = 32
            rows = box([shift] * d, [shift + width] * d)
            cube = DBM(d + 1, rows)
            assert cube.volume(()) == width**d
            low, high = cube.count_bounds(30)
            assert low <= (width + 1)**d <= high
            thick += cube.thick
            chain = [(i, i + 1, 0) for i in range(1, d)]
            # Duplicate facets must receive only one pyramid.
            simplex = DBM(d + 1, rows + chain + chain)
            assert simplex.volume(()) == Fraction(width**d, factorial(d))
            low, high = simplex.count_bounds(30)
            assert low <= comb(width + d, d) <= high
            thick += simplex.thick
    # A two-layer translated strip. It branches onto integral lower-dimensional
    # fibers, each with long free dimensions.
    shift = 2**271 - 97
    width = 70
    rows = box([shift] * 3, [shift + width] * 3) + [(1, 2, 1), (2, 1, 0)]
    strip = DBM(4, rows)
    low, high = strip.count_bounds(24)
    assert low <= (2 * width + 1) * (width + 1) <= high
    assert strip.thin and strip.thick
    return {"exact_small_counts": exact_counts, "thick_leaves": thick + strip.thick,
            "thin_branches": thin + strip.thin, "translated_bits": shift.bit_length()}


def short_floor(value, bits):
    shift = max(0, value.bit_length() - bits)
    return (value >> shift) << shift


class Gaps:
    def __init__(self, keys, bits):
        self.keys = sorted(set(keys))
        self.bits = bits
        self.size = 1
        while self.size < len(self.keys):
            self.size *= 2
        self.tree = [0] * (2 * self.size)
        for i, (a, b) in enumerate(zip(self.keys, self.keys[1:])):
            self.tree[self.size + i] = short_floor(b - a, bits)
        for i in range(self.size - 1, 0, -1):
            self.tree[i] = short_floor(self.tree[2*i] + self.tree[2*i+1], bits)

    def interval(self, lo, hi):
        left = self.size + bisect_left(self.keys, lo)
        right = self.size + bisect_left(self.keys, hi)
        nodes = []
        while left < right:
            if left % 2:
                nodes.append(self.tree[left])
                left += 1
            if right % 2:
                right -= 1
                nodes.append(self.tree[right])
            left //= 2
            right //= 2
        value = 0
        for item in nodes:
            value = short_floor(value + item, self.bits)
        return value


def check_gaps():
    anchor = 2**281
    events = (anchor+7, anchor-25, anchor+39, -anchor+52, 2*anchor-3, 0)
    signed = set(events) | {-x for x in events}
    choices = tuple(product(signed, repeat=2))
    keys = {sum(choice) for choice in choices}
    gaps = Gaps(keys, 18)
    comparisons = narrow = 0
    for left, right in product(choices, repeat=2):
        a, b = sum(left), sum(right)
        la, lb = bisect_left(gaps.keys, a), bisect_left(gaps.keys, b)
        assert (a < b) == (la < lb) and (a == b) == (la == lb)
        width = abs(a - b)
        small = gaps.interval(min(a, b), max(a, b))
        assert width * 999 <= small * 1000 <= width * 1000
        if 0 < width < 128:
            assert small == width
            narrow += 1
        comparisons += 1
    return {"half_sum_comparisons": comparisons, "small_after_cancellation": narrow}


def pair_sum_rank(left, right, rank):
    """Select a rank from sorted rows left[i] + right, without storing the rows."""
    ranges = [(0, len(right)) for _ in left]
    while True:
        weighted = sorted((a + right[(lo+hi)//2], hi-lo)
                          for a, (lo, hi) in zip(left, ranges) if lo < hi)
        total = sum(weight for _, weight in weighted)
        seen = 0
        for pivot, weight in weighted:
            seen += weight
            if 2 * seen >= total:
                break
        cuts = [(bisect_left(right, pivot-a, lo, hi), bisect_right(right, pivot-a, lo, hi))
                for a, (lo, hi) in zip(left, ranges)]
        less = sum(lo_cut-lo for (lo, _), (lo_cut, _) in zip(ranges, cuts))
        equal = sum(hi_cut-lo_cut for lo_cut, hi_cut in cuts)
        if less <= rank < less + equal:
            return pivot
        if rank < less:
            ranges = [(lo, lo_cut) for (lo, _), (lo_cut, _) in zip(ranges, cuts)]
        else:
            rank -= less + equal
            ranges = [(hi_cut, hi) for (_, hi), (_, hi_cut) in zip(ranges, cuts)]
        assert 4 * sum(hi-lo for lo, hi in ranges) <= 3 * total


def check_quantiles():
    rng = Random(2251)
    rank_checks = gap_checks = heavy_checks = 0
    for run in range(24):
        offset = ((1 << 221) + 31) if run % 2 else 0
        # All projection endpoints come from the implicit sums of these lists.
        left = sorted(offset + rng.choice((-58, -13, 4, 23, 49)) for _ in range(5))
        right = sorted(rng.choice((-101, -13, -13, 2, 39, 127)) for _ in range(10))
        sums = sorted(a+b for a in left for b in right)
        for j, v in enumerate(sums):
            assert pair_sum_rank(left, right, j) == v
            rank_checks += 1
        low_bound, high_bound = min(sums)-1, max(sums)+1
        support = {}
        for _ in range(7):
            a, b = sorted(rng.choices(sums, k=2))
            width = rng.randint(1, 8)
            for value in range(a, b+1):
                support[value] = support.get(value, 0) + width
        atom = rng.choice(sums)
        support[atom] = support.get(atom, 0) + 2 * sum(support.values())
        mass = sum(support.values())
        k = 12
        step = Fraction(mass, k)
        error = step / 20
        def cdf(value):
            return sum(w for x, w in support.items() if x <= value)
        def key(rank):
            if rank == 0:
                return low_bound
            if rank == len(sums)+1:
                return high_bound
            return pair_sum_rank(left, right, rank-1)
        thresholds = {low_bound, high_bound}
        bracketed = set()
        for j in range(1, k):
            lo, hi = 0, len(sums)+1
            while hi-lo > 1:
                mid = (lo+hi)//2
                x = key(mid)
                # Bounded comparison perturbations intentionally need not be monotone.
                estimate = cdf(x) + (error if (x+j) % 2 else -error)
                if estimate < j*step:
                    lo = mid
                else:
                    hi = mid
            a, b = key(lo), key(hi)
            assert cdf(a) <= j*step+error and cdf(b) >= j*step-error
            thresholds.update((a, b))
            bracketed.add((a, b))
        ordered = sorted(thresholds)
        for a, b in zip(ordered, ordered[1:]):
            if (a, b) not in bracketed:
                open_mass = sum(w for x, w in support.items() if a < x < b)
                assert open_mass <= step + 2*error
            else:
                assert not any(a < x < b for x in sums)
                stride = max(1, (b-a + k-1)//k)
                for low in range(a+1, b, stride):
                    bucket = sum(w for x, w in support.items() if low <= x < min(low+stride, b))
                    if stride > 1:
                        assert bucket <= 2*step
            gap_checks += 1
        assert atom in thresholds
        heavy_checks += 1
    return {"implicit_sum_ranks": rank_checks, "quantile_gap_checks": gap_checks,
            "isolated_heavy_atoms": heavy_checks}


def down_dyadic(x, bits):
    if not x:
        return x
    exp = x.numerator.bit_length() - x.denominator.bit_length()
    if x < Fraction(2)**exp:
        exp -= 1
    quantum = Fraction(2)**(exp-bits+1)
    return (x//quantum)*quantum


def matrix_product(a, b, rounding):
    rows = []
    for row in a:
        entries = []
        for column in zip(*b):
            total = Fraction(0)
            for x, y in zip(row, column):
                total = rounding(total + rounding(x*y))
            entries.append(total)
        rows.append(tuple(entries))
    return tuple(rows)


def check_shadow():
    rng = Random(2271)
    bits = 15
    one = Fraction(1)
    identity = ((one, 0), (0, one))
    c, eta, fee = Fraction(3,32), Fraction(5,32), Fraction(1,8192)
    rounded = lambda v: down_dyadic(v, bits)
    strict = 0
    for _ in range(18):
        gains = [rng.choice((-1,0,1)) for _ in range(20)]
        actual = identity
        tags = []
        for g in gains:
            # Nonnegative split and return act on disjoint time labels; the
            # extra channel is kept alive to exercise genuine matrix dot sums.
            raw = (((1-c)*(1+eta*(g-fee)), c), (c, 1-c))
            actual = matrix_product(raw, actual, lambda v: v)
            tags.append((1, tuple(tuple(rounded(v) for v in row) for row in raw)))
            while len(tags) >= 2 and tags[-1][0] == tags[-2][0]:
                n, later = tags.pop()
                _, earlier = tags.pop()
                tags.append((2*n, matrix_product(later, earlier, rounded)))
        approx = identity
        for _, tag in tags:
            approx = matrix_product(tag, approx, rounded)
        # Path has at most twenty primitive factors. Binary matrix dots incur
        # at most four gate levels at each composition, along with the sources.
        lower = (1-Fraction(1,2**(bits-1)))**(20*(4*20+1))
        for ra, rb in zip(actual, approx):
            for x, y in zip(ra, rb):
                assert lower*x <= y <= x
                strict += y < x
    assert strict > 0
    return {"ordered_shadow_products": 18, "strict_shadow_debits": strict}


def check_capacity_grid():
    rng = Random(2293)
    markets = [[Fraction(1)] * j for j in (1, 4, 64)]
    markets += [[Fraction(2)**power for power in (-281, -111, 3, 96, 217)],
                [Fraction(2)**-271] * 25 + [Fraction(2)**271]]
    for _ in range(27):
        markets.append([Fraction(rng.randrange(1, 4096))*Fraction(2)**rng.randrange(-105, 106)
                        for _ in range(rng.randrange(3, 65))])
    fee = Fraction(1,128)
    strict = dropped = 0
    for weights in markets:
        n, mass = len(weights), sum(weights)
        d = Fraction(0)
        for w in weights:
            d = down_dyadic(d+w, 18)
        assert mass / 2 <= d <= mass
        target = fee*d/(32*n)
        delta = Fraction(2)**(target.numerator.bit_length()-target.denominator.bit_length())
        if delta > target:
            delta /= 2
        assert delta <= target < 2*delta
        capacities = [w//delta for w in weights]
        assert sum(capacities) <= 128*n/fee
        loss = mass - sum(capacities)*delta
        assert 0 <= loss < n*delta <= mass*fee/32
        strict += loss > 0
        dropped += capacities.count(0)
    assert strict and dropped
    return {"total_mass_grids": len(markets), "nonzero_grid_losses": strict,
            "discarded_small_capacities": dropped}


def schedule_checks():
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    from research.stage22.schedules import PARAMETERS
    results = {}
    for name, quotas, claimed in (
        ("no_peak_cap", ((5,1560),(5,1248),(5,998),(4,907),(3,807)), Fraction("71.34")),
        ("peak_23", ((5,740),)*9 + ((3,770),), Fraction("89.70")),
    ):
        stage_size = sum(Fraction(x, 100) for _, x in quotas)
        prefix = gain = Fraction(0)
        total, peak = Fraction(89,4), Fraction(81,4)
        delayed_work = []
        for k, hundredths in quotas:
            x = Fraction(hundredths, 100)
            ell = x-4
            h, t = 1+k//2, k-k//2
            g = k+1
            group_cost = 4 + max(k*ell+Fraction(4,t), 4+h*ell)
            total = max(total, 2+prefix+g+group_cost)
            prefix += x
            total = max(total, 2+prefix+2*g+4, 2+prefix+g+4, 2+prefix+13)
            peak = max(peak, g+k*ell, g+4+h*ell, g+x+4, 2*g+4, 13)
            gain += ell/PARAMETERS[k].a_upper
            remaining = stage_size-prefix
            factor = Fraction({3:22, 4:28, 5:32}[k], 100) if remaining else Fraction(0)
            charge = g+max((k-1)*ell+Fraction(4,t), 4+(h-1)*ell)
            delayed_work.append(charge+factor*ell-remaining)
        assert claimed-Fraction(1,100) < total <= claimed and gain > 1
        assert max(delayed_work) < Fraction(81,4)
        if name == "peak_23":
            assert peak <= 23
        results[name] = {"total": str(total), "peak": str(peak),
                         "leaf_gain": str(gain), "proposal_exponent": str(prefix),
                         "two_probe_market_charges": [str(d) for d in delayed_work],
                         "lookahead_peak": "81/4"}
    return {"schedule_certificates": results}


def check():
    return {**check_shapes(), **check_gaps(), **check_quantiles(),
            **check_shadow(), **check_capacity_grid(), **schedule_checks()}


if __name__ == "__main__":
    import json
    print(json.dumps(check(), sort_keys=True))
