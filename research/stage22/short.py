"""Finite exact checks for the tree-box and sparse-prefix arguments."""

from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.check_market_summary import circulation_price


class PrefixInteger:
    """Stored magnitude with all most-significant prefixes modulo a prime."""

    def __init__(self, value, prime):
        assert value >= 0
        self.bits = tuple(map(int, reversed(bin(value)[2:])))
        self.prefix = [0] * (len(self.bits) + 1)
        for j in reversed(range(len(self.bits))):
            self.prefix[j] = (2 * self.prefix[j + 1] + self.bits[j]) % prime

    def length(self):
        return len(self.bits)

    def residue(self, j, prime):
        return self.prefix[j] if j < len(self.bits) else 0

    def bit(self, j):
        return self.bits[j] if j < len(self.bits) else 0


class SparseInteger:
    """Positive short mantissa times a power of two; no wide table."""

    def __init__(self, mantissa, shift):
        assert mantissa >= 0 and shift >= 0
        self.mantissa = mantissa
        self.shift = shift

    def length(self):
        return self.shift + self.mantissa.bit_length()

    def residue(self, j, prime):
        if j >= self.shift:
            return (self.mantissa >> (j - self.shift)) % prime
        return (self.mantissa * pow(2, self.shift - j, prime)) % prime

    def bit(self, j):
        return (self.mantissa >> (j - self.shift)) & 1 if j >= self.shift else 0


def fingerprint(terms, prime, precision):
    """Return (sign, nonnegative mantissa, shift) with a lower approximation."""
    height = sum(abs(c) for c, _ in terms)
    assert prime > 10 * height + 1
    high = max(x.length() for _, x in terms)

    def centered(j):
        value = sum(c * x.residue(j, prime) for c, x in terms) % prime
        return value - prime if 2 * value > prime else value

    lo, hi = -1, high
    while hi - lo > 1:
        j = (lo + hi) // 2
        if abs(centered(j)) > 2 * height:
            lo = j
        else:
            hi = j
    if lo == -1:
        value = centered(0)
        return (value > 0) - (value < 0), abs(value), 0

    value = centered(lo)
    for _ in range(min(lo, precision + 3)):
        lo -= 1
        value = 2 * value + sum(c * x.bit(lo) for c, x in terms)
    sign = (value > 0) - (value < 0)
    return sign, abs(value) - (height if lo else 0), lo


def floor_sparse(value, k):
    shift = max(0, value.bit_length() - k.bit_length() - 1)
    return (value >> shift) << shift


def tree_boxes(dist, k):
    """Finite oracle using exact coordinates, for comparison to true leaves."""
    n = len(dist)
    edges = list(combinations(range(n), 2))
    widths = {(i, j): dist[i][j] + dist[j][i] for i, j in edges}
    # dist[i][j] bounds x_j-x_i; choose a potential attaining all 0-origin bounds.
    base = dist[0]
    component = list(range(n))
    tree = []
    for i, j in sorted(edges, key=lambda e: (widths[e], e)):
        if component[i] == component[j]:
            continue
        tree.append((i, j))
        old, new = component[j], component[i]
        component = [new if t == old else t for t in component]

    # Tree-edge integer differences centered at base.
    axes = []
    for i, j in tree:
        b = base[j] - base[i]
        left = floor_sparse(b + dist[j][i], k)
        right = floor_sparse(dist[i][j] - b, k)
        width = widths[i, j]
        exponent = max(0, (width // k).bit_length() - 1)
        step = 1 << exponent
        axes.append([(max(-left, t * step), min(right, (t + 1) * step - 1))
                     for t in range((-left) // step, right // step + 1)])

    # coef[v] reconstructs the original v coordinate from its path from 0.
    adj = [[] for _ in range(n)]
    for t, (i, j) in enumerate(tree):
        adj[i].append((j, t, 1))
        adj[j].append((i, t, -1))
    coef = [[0] * len(tree) for _ in range(n)]
    todo = [(0, -1)]
    while todo:
        i, parent = todo.pop()
        for j, t, sign in adj[i]:
            if j != parent:
                coef[j] = coef[i].copy()
                coef[j][t] = sign
                todo.append((j, i))

    for i, j in edges:
        for t, e in enumerate(tree):
            if coef[j][t] != coef[i][t]:
                assert widths[e] <= widths[i, j]

    representatives = []
    for box in product(*axes):
        def upper(i, j):
            delta = [b - a for a, b in zip(coef[i], coef[j])]
            return base[j] - base[i] + sum(v * (hi if v > 0 else lo)
                      for v, (lo, hi) in zip(delta, box))

        if any(upper(i, j) > dist[i][j] for i in range(n) for j in range(n)):
            continue
        representative = tuple(base[i] + sum(v * lo for v, (lo, _) in zip(coef[i], box))
                               for i in range(n))
        mass = 1
        for lo, hi in box:
            mass *= hi - lo + 1
        representatives.append((representative, mass))
    return representatives


def check_trees(rng):
    leaves = point_count = box_count = lost_count = 0
    largest_error = Fraction(0)
    for d in (2, 3):
        for _ in range(18):
            extent = 7 if d == 2 else 4
            n = d + 1
            dist = [[0 if i == j else (extent if i * j == 0 else 2 * extent)
                     for j in range(n)] for i in range(n)]
            for _ in range(2 * d):
                i, j = rng.sample(range(n), 2)
                dist[i][j] = min(dist[i][j], rng.randrange(0, 2 * extent + 1))
            for h, i, j in product(range(n), repeat=3):
                dist[i][j] = min(dist[i][j], dist[i][h] + dist[h][j])
            points = [(0,) + x for x in product(range(-extent, extent + 1), repeat=d)]
            points = [x for x in points if all(x[j] - x[i] <= dist[i][j]
                      for i in range(n) for j in range(n))]
            assert all(max(x[j] - x[i] for x in points) == dist[i][j]
                       for i in range(n) for j in range(n))
            for k in (2, 4, 8, 32):
                market = tree_boxes(dist, k)
                mass = sum(w for _, w in market)
                assert 0 <= mass <= len(points)
                if max(dist[i][j] + dist[j][i] for i, j in combinations(range(n), 2)) < k:
                    assert mass == len(points) == len(market)
                pointset = set(points)
                assert all(x in pointset for x, _ in market)
                leaves += 1
                point_count += len(points)
                box_count += len(market)
                lost_count += len(points) - mass
                i, j = rng.sample(range(n), 2)
                threshold = rng.randint(-extent, extent)
                def score(x):
                    v = x[i] - x[j] - threshold
                    return (v > 0) - (v < 0)
                exact = sum(map(score, points))
                approx = sum(w * score(x) for x, w in market)
                largest_error = max(largest_error, Fraction(abs(exact - approx), len(points)))
    assert lost_count and largest_error
    return leaves, point_count, box_count, lost_count, largest_error


def check_fingerprints(rng):
    prime = (1 << 127) - 1
    checked = zero = negative = 0
    for bits in (20, 80, 240, 800):
        for _ in range(80):
            a, b = rng.getrandbits(bits), rng.getrandbits(bits)
            c = rng.randrange(-8, 9)
            shift = rng.randrange(bits)
            m = rng.randrange(1, 64)
            eps = rng.choice([0, 1, -1, 5, -23, rng.getrandbits(bits // 2)])
            x = a + b + c * (m << shift) + eps
            terms = [(1, PrefixInteger(a, prime)), (1, PrefixInteger(b, prime)),
                     (c, SparseInteger(m, shift)),
                     (-1 if x >= 0 else 1, PrefixInteger(abs(x), prime))]
            sign, mantissa, exponent = fingerprint(terms, prime, 12)
            true_value = -eps
            lower = mantissa << exponent
            assert sign == (true_value > 0) - (true_value < 0)
            assert (1 - Fraction(1, 4096)) * abs(true_value) <= lower <= abs(true_value)
            checked += 1
            zero += sign == 0
            negative += sign < 0
    # A low-bit exact answer is required if exact ordering or ties are needed.
    # Modulo 17 a binary search can miss the first true threshold.
    assert any(fingerprint([(1, PrefixInteger(x, 17))], 17, 4)[0] != 1
               for x in range(1, 300))
    return checked, zero, negative


def goods_price(menus, goods):
    """An indexed two-hop residual graph, with each bank weight split into units."""
    units = []
    for side, weight, entries in menus:
        bids = {}
        for item, bid in entries:
            bids[item] = max(bid, bids.get(item, bid))
        units.extend((side, bids) for _ in range(weight))
    banked = len(units)
    if not banked:
        return (0,) * goods, 0, 0
    source, sink = goods, goods + 1
    size = goods + 2
    assigned = [None] * banked
    version = [0] * banked
    # Only records from the current quote are retained. Each stale heap record
    # costs one removal in the entire pricing call.
    heaps = [[[] for _ in range(size)] for _ in range(size)]

    def install(index, new):
        side, bids = units[index]
        assigned[index] = new
        version[index] += 1
        bank = source if side == 1 else sink
        old_vertex = bank if new is None else new
        old_bid = 0 if new is None else bids[new]
        choices = list(bids.items())
        if new is not None:
            choices.append((bank, 0))
        for item, bid in choices:
            if item == old_vertex:
                continue
            u, v = (old_vertex, item) if side == 1 else (item, old_vertex)
            heappush(heaps[u][v], (old_bid - bid, index, version[index], item))

    for index in range(banked):
        install(index, None)

    def core(bypass):
        graph = [[] for _ in range(size)]
        for u in range(size):
            for v in range(size):
                cell = heaps[u][v]
                while cell and version[cell[0][1]] != cell[0][2]:
                    heappop(cell)
                if cell:
                    cost, index, _, item = cell[0]
                    graph[u].append((v, cost, index, item))
        graph[source].append((sink, 0, -1, -1))
        if bypass:
            graph[sink].append((source, 0, -1, -1))
        return graph

    potentials = [0] * size
    initial = core(0)
    for u in [source, *range(goods), sink]:
        for v, cost, _, _ in initial[u]:
            potentials[v] = min(potentials[v], potentials[u] + cost)

    bypass = changes = 0
    for _ in range(banked):
        graph = core(bypass)
        dist, prev = [None] * size, [None] * size
        dist[source] = 0
        pending = [(0, source)]
        while pending:
            du, u = heappop(pending)
            if du != dist[u]:
                continue
            for v, cost, index, item in graph[u]:
                reduced = cost + potentials[u] - potentials[v]
                assert reduced >= 0
                candidate = du + reduced
                if dist[v] is None or candidate < dist[v]:
                    dist[v], prev[v] = candidate, (u, index, item)
                    heappush(pending, (candidate, v))
        bound = dist[sink]
        assert bound is not None
        potentials = [p + (bound if d is None else min(d, bound))
                      for p, d in zip(potentials, dist)]
        touched, v = set(), sink
        while v != source:
            u, index, item = prev[v]
            if index < 0:
                assert (u, v) == (source, sink)
                bypass += 1
            else:
                assert index not in touched
                touched.add(index)
                changes += assigned[index] is not None
                install(index, item if item < goods else None)
            v = u
    assert bypass > 0 and potentials[source] == potentials[sink]
    assert all(cost + potentials[u] - potentials[v] >= 0
               for u, es in enumerate(core(bypass)) for v, cost, _, _ in es)
    price = tuple(potentials[source] - potentials[i] for i in range(goods))
    value = sum(bids[item] for (_, bids), item in zip(units, assigned) if item is not None)
    return price, value, changes


def check_goods(rng):
    prices = replies = exchanges = discarded = 0
    for case in range(50):
        goods = 2 + case % 2
        pool = []
        for j in range(3 + case % 7):
            side = 1 if case == 0 or j % 2 == 0 else -1
            bids = [(i, rng.randrange(-5, 6)) for i in range(goods) if rng.randrange(5)]
            if bids and j % 3 == 0:
                bids.append((bids[0][0], bids[0][1] + 1))
            if case % 7 == 0:
                bids = [(i, v << 240) for i, v in bids]
            pool.append((side, Fraction(rng.randrange(1, 9), 1 << rng.randrange(8)), bids))
        mass = sum(w for _, w, _ in pool)
        scale = 4 * len(pool)
        menus = [(s, int(scale * w / mass), bids) for s, w, bids in pool]
        price, value, moved = goods_price(menus, goods)
        _, independent = circulation_price(menus, goods)
        assert value == independent
        assert sum(a * max([0] + [v - s * price[i] for i, v in bids])
                   for s, a, bids in menus) == value
        loss = sum(w / mass - Fraction(a, scale)
                   for (_, w, _), (_, a, _) in zip(pool, menus))
        for feedback in product((-1, 0, 1), repeat=goods):
            actual = quantized = 0
            for (side, w, bids), (_, a, _) in zip(pool, menus):
                menu = [(0, 0)] + [(v - side * price[i], side * feedback[i]) for i, v in bids]
                best = max(v for v, _ in menu)
                score = min(g for v, g in menu if v == best)
                actual += w / mass * score
                quantized += Fraction(a, scale) * score
            assert quantized <= 0 and abs(actual - quantized) <= loss
            replies += 1
        prices += 1
        discarded += sum(a == 0 for _, a, _ in menus)
        exchanges += moved
    assert exchanges and discarded
    return prices, replies, exchanges, discarded


def check_exchange_chains():
    checks = 0
    for goods in range(2, 8):
        # The last buyer can only enter good 0. All previous buyers on
        # 0,...,goods-2 must move one place to reach the last available seller.
        menus = [(1, 1, [(i, 100-10*i), (i+1, 99-10*i)]) for i in range(goods-1)]
        menus.append((1, 1, [(0, 1)]))
        menus.extend((-1, 1, [(i, 10 if i == goods-1 else 20)]) for i in range(goods))
        _, value, exchanges = goods_price(menus, goods)
        _, expected = circulation_price(menus, goods)
        assert value == expected and exchanges == goods-1
        checks += 1
    return checks


if __name__ == "__main__":
    rng = Random(220426)
    print("signed-prefix checks, ties, negatives:", *check_fingerprints(rng))
    print("leaves, points with multiplicity, boxes, omitted mass, maximum test error:",
          *check_trees(rng))
    print("goods prices, feedbacks, reassigned units, zero quantized weights:", *check_goods(rng))
    print("forced exchange chains (two to seven goods):", check_exchange_chains())
