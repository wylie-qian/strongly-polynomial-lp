"""Check short market arithmetic, arbitrary frozen cuts, and exact prefix costs."""

from bisect import bisect_right
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from functools import total_ordering
from heapq import heappop, heappush
from itertools import product
from math import ceil
from pathlib import Path
from random import Random
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import menu_gain
from research.stage22.short import fingerprint
from research.stage24.cold import ray
from research.stage25.charge import TREES


@dataclass(frozen=True, slots=True)
class Bits:
    residue: int
    ones: int
    low: 'Bits | None' = None
    high: 'Bits | None' = None


class Words:
    def __init__(self, width, prime):
        assert width > 0 and width & (width - 1) == 0
        self.width = width
        self.prime = prime
        self.powers = {1 << i: pow(2, 1 << i, prime) for i in range(width.bit_length())}
        self.zeros = {1: Bits(0, 0)}
        self.ones = {1: Bits(1, 1)}
        for w in tuple(self.powers)[1:]:
            self.zeros[w] = self.join(self.zeros[w//2], self.zeros[w//2], w//2)
            self.ones[w] = self.join(self.ones[w//2], self.ones[w//2], w//2)

    def join(self, low, high, half):
        return Bits((low.residue + self.powers[half]*high.residue) % self.prime,
                    low.ones + high.ones, low, high)

    def read(self, value, width):
        if value == 0:
            return self.zeros[width]
        if width == 1:
            assert value == 1
            return self.ones[width]
        half = width//2
        low = self.read(value & ((1 << half) - 1), half)
        high = self.read(value >> half, half)
        return self.join(low, high, half)

    def suffix_add(self, node, width, j):
        """Add 2**j. Return the new node and carry outside this node."""
        if j == 0 and node.ones == width:
            return self.zeros[width], 1
        if width == 1:
            return self.ones[width], 0
        half = width//2
        low, high = node.low, node.high
        if j < half:
            low, carry = self.suffix_add(low, half, j)
            if carry == 0:
                return self.join(low, high, half), 0
            j = half
        high, carry = self.suffix_add(high, half, j-half)
        return self.join(low, high, half), carry

    def make(self, value):
        assert 0 <= value < 1 << self.width
        return Word(self, self.read(value, self.width))


@dataclass(frozen=True, slots=True)
class Word:
    words: Words
    root: Bits

    def length(self):
        return self.words.width

    def residue(self, j, prime):
        assert prime == self.words.prime
        if j >= self.length():
            return 0
        n, width = self.root, self.length()
        high = 0
        while j and width > 1:
            half = width//2
            if j < half:
                high = (high*self.words.powers[half]+n.high.residue) % prime
                n = n.low
            else:
                n = n.high
                j -= half
            width = half
        return (high*self.words.powers[width]+n.residue) % prime

    def bit(self, j):
        if j >= self.length():
            return 0
        n, width = self.root, self.length()
        while width > 1:
            width //= 2
            if j < width:
                n = n.low
            else:
                j -= width
                n = n.high
        return n.ones

    def add_sparse(self, mantissa, shift):
        assert mantissa >= 0 and shift >= 0
        n = self.root
        while mantissa:
            low_bit = mantissa & -mantissa
            j = low_bit.bit_length() - 1 + shift
            assert j < self.length()
            n, carry = self.words.suffix_add(n, self.length(), j)
            assert carry == 0
            mantissa -= low_bit
        return Word(self.words, n)

    def integer(self):
        """Reference materialization at the actual output boundary."""
        return sum(self.bit(j) << j for j in range(self.length()))


@total_ordering
@dataclass(frozen=True, eq=False)
class Price:
    terms: tuple = ()

    def sign(self):
        if not self.terms:
            return 0
        return fingerprint(self.terms, self.terms[0][1].words.prime, 0)[0]

    def __add__(self, other):
        return Price(self.terms + other.terms)

    def __sub__(self, other):
        return Price(self.terms + tuple((-c, v) for c, v in other.terms))

    def __eq__(self, other):
        return (self-other).sign() == 0

    def __lt__(self, other):
        return (self-other).sign() < 0

    def integer(self):
        return sum(c*v.integer() for c, v in self.terms)


def price_atom(value, words):
    return Price(()) if value == 0 else Price(((1 if value > 0 else -1, words.make(abs(value))),))


def symbolic_goods_price(menus, goods, words):
    """Unit augmentations with the sink fixed at potential zero."""
    units = []
    for side, count, entries in menus:
        bids = {}
        for item, bid in entries:
            bids[item] = max(bid, bids.get(item, bid))
        symbolic = {item: price_atom(bid, words) for item, bid in bids.items()}
        units.extend((side, symbolic) for _ in range(count))
    source, sink = goods, goods+1
    size = goods+2
    zero = Price()
    assigned = [None] * len(units)
    version = [0] * len(units)
    heaps = [[[] for _ in range(size)] for _ in range(size)]

    def install(index, new):
        side, bids = units[index]
        assigned[index] = new
        version[index] += 1
        bank = source if side == 1 else sink
        prev = bank if new is None else new
        old_bid = zero if new is None else bids[new]
        choices = list(bids.items())
        if new is not None:
            choices.append((bank, zero))
        for item, bid in choices:
            if item == prev:
                continue
            u, v = (prev, item) if side == 1 else (item, prev)
            heappush(heaps[u][v], (old_bid-bid, index, version[index], item))

    def core(bypass):
        graph = [[] for _ in range(size)]
        for u in range(size):
            for v, cell in enumerate(heaps[u]):
                while cell and version[cell[0][1]] != cell[0][2]:
                    heappop(cell)
                if cell:
                    cost, index, _, item = cell[0]
                    graph[u].append((v, cost, index, item))
        graph[source].append((sink, zero, -1, sink))
        if bypass:
            graph[sink].append((source, zero, -1, source))
        return graph

    for index in range(len(units)):
        install(index, None)
    potentials = [zero] * size
    graph = core(0)
    for u in [source, *range(goods), sink]:
        for v, cost, _, _ in graph[u]:
            potentials[v] = min(potentials[v], potentials[u]+cost)
    anchor = potentials[sink]
    potentials = [value-anchor for value in potentials]

    bypass = moves = longest = 0
    for _ in units:
        graph = core(bypass)
        reached = set()
        costs, prev = [None] * size, [None] * size
        costs[source] = zero
        while sink not in reached:
            distance, u = min((cost+potentials[source]-potentials[v], v)
                              for v, cost in enumerate(costs)
                              if cost is not None and v not in reached)
            reached.add(u)
            if u == sink:
                break
            for v, cost, index, item in graph[u]:
                if v in reached:
                    continue
                assert cost+potentials[u]-potentials[v] >= zero
                candidate = costs[u] + cost
                if costs[v] is None or candidate < costs[v]:
                    costs[v], prev[v] = candidate, (u, index, item)

        for v in reached:
            assert costs[v]+potentials[source]-potentials[v] <= distance
        potentials = [costs[v]-costs[sink] if v in reached else value
                      for v, value in enumerate(potentials)]
        longest = max(longest, *(len(p.terms) for p in potentials))
        assert longest <= 4*(size-1)
        v, touched = sink, set()
        while v != source:
            u, index, item = prev[v]
            if index < 0:
                assert (u, v) == (source, sink)
                bypass += 1
            else:
                assert index not in touched
                touched.add(index)
                moves += assigned[index] is not None
                install(index, item if item < goods else None)
            v = u
        assert all(cost+potentials[u]-potentials[v] >= zero
                   for u, es in enumerate(core(bypass)) for v, cost, _, _ in es)
    assert potentials[source] == potentials[sink] or not units
    value = sum(bids[item].integer() for (_, bids), item in zip(units, assigned, strict=True)
                if item is not None)
    quote = tuple((potentials[source]-potentials[i]).integer() for i in range(goods))
    return quote, value, moves, longest


@dataclass(frozen=True)
class FrozenPrior:
    """Tuple is the finite reference for the proof's persistent rank tree."""
    endpoints: tuple

    def cut(self, *points):
        return FrozenPrior(tuple(sorted(set(self.endpoints).union(points))))

    def leaf(self, x):
        i = bisect_right(self.endpoints, x)-1
        return self.endpoints[i], self.endpoints[i+1]

    def raw_mass(self, start, end):
        if start == end:
            return F(0)
        bounds = self.endpoints
        a, b = bisect_right(bounds, start)-1, bisect_right(bounds, end-1)-1
        if a == b:
            return F(end-start, bounds[a+1]-bounds[a])
        return F(bounds[a+1]-start, bounds[a+1]-bounds[a]) + (b-a-1) + F(
            end-bounds[b], bounds[b+1]-bounds[b])

    def mass(self, start, end):
        return self.raw_mass(start, end)/(len(self.endpoints)-1)


def round_down(value, precision):
    if not value:
        return F(0)
    assert value > 0
    n, d = value.numerator, value.denominator
    e = n.bit_length() - d.bit_length() - precision
    if e >= 0:
        scaled = n//(d << e)
        return F(scaled << e)
    return F((n << -e)//d, 1 << -e)


def approximate_cuts(prior, entries, buckets, precision):
    """Use only short mass approximations at the selected search positions."""
    floor = lambda x: round_down(x, precision)
    ends = sorted({*prior.endpoints, *(x for a, b, _ in entries for x in (a, b))})

    def cdf(x):
        total = F(0)
        for a, b, density in entries:
            if x > a:
                total = floor(total + floor(floor(density)*floor(prior.mass(a, min(b, x)))))
        return total

    total = cdf(ends[-1])
    if total == 0:
        return prior.endpoints[::len(prior.endpoints)-1]
    tolerance = total * F(4*len(entries)+4, 1 << (precision-2))
    cuts = {ends[0], ends[-1]}

    def locate(target, points):
        low, high = 0, len(points)-1
        while high-low > 1:
            mid = (low+high)//2
            v = points[mid]
            approx = cdf(v)
            if abs(approx-target) <= tolerance:
                return v, v
            if approx < target:
                low = mid
            else:
                high = mid
        return points[low], points[high]

    for j in range(1, buckets):
        target = j*total/buckets
        a, b = locate(target, ends)
        if a != b:
            step = 1 << max(0, ((b-a)//buckets).bit_length()-1)
            a, b = locate(target, tuple(range(a, b, step))+(b,))
        cuts.update((a, b))
    return tuple(sorted(cuts))


def check_prior_cash(rng, words):
    stats = Counter()
    for case in range(72):
        # Deliberately very uneven cuts, including length-one leaves and 750-bit gaps.
        radius = 1 << (12 if case % 2 else 750)
        prior = FrozenPrior((0, radius)).cut(1, 2, radius//3, radius-17)
        points = sorted({0, radius, *[rng.randrange(radius) for _ in range(8)]})
        entries = [(a, b, F(rng.randrange(1, 64), 1 << rng.randrange(1020)))
                   for a, b in zip(points, points[2:])]
        cuts = approximate_cuts(prior, entries, 11, 60)
        total = sum(density*prior.mass(a, b) for a, b, density in entries)
        for l, u in zip(cuts, cuts[1:]):
            weight = sum(density*prior.mass(max(a, l), min(b, u))
                         for a, b, density in entries if max(a, l) < min(b, u))
            assert u-l == 1 or weight < total*F(1, 10)
            stats['bands'] += 1
        live = prior
        values = (0, radius-1, radius//3, rng.randrange(radius))
        depth = dict.fromkeys(values, F(1))
        for point in cuts:
            updated = live.cut(point)
            for v in values:
                a, b = live.leaf(v)
                l, u = updated.leaf(v)
                assert a <= l < u <= b
                depth[v] *= F(u-l, b-a)
                assert prior.mass(l, u) == depth[v]/(len(prior.endpoints)-1)
                assert depth[v] >= F(1, radius)
                stats['telescoping'] += 1
            live = updated
        cash_coeff = F(1, 1 << rng.randrange(1000))
        payouts = [cash_coeff*F(rng.randrange(1, 32), 1 << rng.randrange(1000)) for _ in values]
        terminal = sum(payouts)
        parent = cash_coeff*len(values)
        short_terminal = sum(round_down(z, 64) for z in payouts)
        short_parent = round_down(parent, 64)
        eps = F(1, 1 << 59)
        refund = round_down((1-eps)*short_terminal/short_parent, 64)
        assert (1-3*eps)*terminal <= refund*parent <= terminal
        stats['refunds'] += 1
        gap = (radius-1).bit_length()-1
        chosen = words.make(radius-1).add_sparse(29, gap)
        answer = radius-1+(29 << gap)
        assert all(chosen.residue(j, words.prime) == (answer >> j) % words.prime
                   for j in (0, 1, gap, gap+1, gap+5, words.width))
        assert chosen.integer() == answer
        stats['sparse_carry'] += 1
    return stats


def check_markets(rng, words):
    stats = Counter()
    for case in range(80):
        goods = 2+case % 5
        scale = 1 << (920 if case % 2 else 14)
        menus = [(1 if j % 2 else -1, rng.randrange(4),
                  [(rng.randrange(goods), scale*rng.randrange(-4, 5)+rng.randrange(-6, 7))
                   for _ in range(1+case % 4)]) for j in range(2+case % 7)]
        if case % 7 == 0:
            menus = [(1, count, bids) for _, count, bids in menus]
        y, objective, changes, longest = symbolic_goods_price(menus, goods, words)
        _, exact = circulation_price(menus, goods)
        assert exact == objective
        assert sum(a*max(0, *(b-h*y[i] for i, b in bids)) for h, a, bids in menus) == exact
        for reply in product((-1, 1), repeat=goods):
            gain = 0
            for h, a, bids in menus:
                scores = [(0, 0), *((b-h*y[i], h*reply[i]) for i, b in bids)]
                best = max(x for x, g in scores)
                gain += a*min(g for x, g in scores if x == best)
            assert gain <= 0
            stats['feedbacks'] += 1
        stats['markets'] += 1
        stats['changes'] += changes
        stats['longest_potential'] = max(stats['longest_potential'], longest)
    assert stats['changes']
    return stats


def check_real_labels(rng):
    stats = Counter()
    words = Words(16, (1 << 61)-1)
    denominations = 160
    fee = F(1, 6)
    learning = F(1, 8)
    for side in (-1, 1):
        oracle = ray(side, 3, 4)
        oracle.zero()
        menus = [(h, tuple(zip(slots, bids, strict=True)))
                 for h in (-1, 1) for slots in ((0, 0), (0, 1), (1, 1))
                 for bids in product((1, 2), repeat=2)]
        weights = [F(rng.randrange(1, 14), 8) for _ in menus]
        assert F(len(menus), denominations) < fee
        for _ in range(4):
            total = sum(weights)
            bank = [(h, int(denominations*w/total), bids)
                    for (h, bids), w in zip(menus, weights, strict=True)]
            price, cost, _, _ = symbolic_goods_price(bank, 2, words)
            assert circulation_price(bank, 2)[1] == cost
            actual = oracle.quote(price).labels
            assert len(actual) == 2
            for feedback in product((-1, 1), repeat=2):
                income = sum(w*menu_gain(h, bids, price, feedback)
                             for (h, bids), w in zip(menus, weights, strict=True))
                assert income <= fee*total
                stats['clearings'] += 1
            weights = [w*(1+learning*(menu_gain(h, bids, price, actual)-fee))
                       for (h, bids), w in zip(menus, weights, strict=True)]
            assert min(weights) > 0 and sum(weights) <= total
            stats['calibrated_quotes'] += 1
        stats['cold_restarts'] += len(oracle.failures)
    assert stats['cold_restarts'] == 2
    return stats


def schedule(slots, quotas, c, base, expected):
    q = tuple(map(F, quotas))
    credit = sum(x/TREES[k].exponent for k, x in zip(slots, q, strict=True))
    assert credit > 1
    blocks = [ceil((k+1)*x) for k, x in zip(slots, q, strict=True)]
    prefix = F(4)
    time = F(89, 4)
    for k, x, count in zip(slots, q, blocks, strict=True):
        scan = k+1+(k+1)*x/count
        assert scan <= k+2 <= k+base < F(81, 4)
        prefix += x
        time = max(time, 2+prefix+k+base)
    time = max(time, 2+prefix+F(c))
    assert time == F(expected)
    return {'slots': slots, 'quotas': quotas, 'block_counts': blocks, 'credit': str(credit),
            'queries_per_epoch': str(prefix), 'overall': str(time), 'worst_quote': '81/4'}


def checks():
    rng = Random(2737)
    words = Words(1024, (1 << 127)-1)
    for _ in range(128):
        x = rng.randrange(1 << 1024)
        word = words.make(x)
        for j in (0, rng.randrange(1024), 511, 512, 513, 1023, 1024):
            assert word.residue(j, words.prime) == (x >> j) % words.prime
    carry = words.make((1 << 777)-1).add_sparse(1, 0)
    assert carry.integer() == 1 << 777
    return {'partition': dict(check_prior_cash(rng, words)),
            'flow': dict(check_markets(rng, words)),
            'real_labels': dict(check_real_labels(rng)),
            'schedules': {
                'mixed': schedule((7, 6), ('29.519122969', '1'), '9.00001', 3, '45.519132969'),
                'bits': schedule((7, 6, 5), ('28.588327139', '1', '.99999'),
                                 '9.00001', 4, '45.588327139'),
                'mixed_c8': schedule((7, 6, 5), ('28.588327139', '1', '.99999'),
                                     '8.00001', 3, '44.588327139'),
                'bits_c8': schedule((7, 6, 5, 4), ('27.794667954', '1', '1', '.99999'),
                                    '8.00001', 4, '44.794667954'),
                'mixed_shared_c8': schedule((7, 6), ('29.519132867', '.99999'),
                                            '8.00001', 2, '44.519132867'),
            }}


if __name__ == '__main__':
    print(json.dumps(checks(), indent=2, sort_keys=True))
