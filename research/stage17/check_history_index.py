"""Four-slot online history index checked against an independent finite-grid market.

Each of the ten directions has its own insertion-only B+ tree. The geometric
index cuts just the crossed integer cells, links the next-level cells after a
promotion, and maintains weighted first moments through affine wealth updates.
Small grids use enumerated unweighted moments. A second test at large radius
uses the symbolic fixed-dimensional oracle of Stage 16 and closed-form totals.
This tests the data structure, not whole-LP running time.
"""

from bisect import bisect_right
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage16.symbolic_pool import _moment


DIRECTIONS = list(combinations(range(5), 2))
ZERO = (0,) * 5
IDENTITY = (1, 0)


def total(vectors):
    ans = list(ZERO)
    for vector in vectors:
        for i, value in enumerate(vector):
            ans[i] += value
    return tuple(ans)


def affine(moments, raw, update):
    a, b = update
    return tuple(a * x + b * y for x, y in zip(moments, raw))


def compose(later, earlier):
    a, b = later
    c, d = earlier
    return (a * c, a * d + b)


class Block:
    def __init__(self, low, level, children=()):
        self.low = low
        self.level = level
        self.children = list(children)


class DirectionTree:
    """Leaves are consecutive intervals. A full internal block splits 2+2."""

    def __init__(self):
        self.root = Block(float("-inf"), 0)
        self.separators = set()

    def insert(self, k):
        """Install a separator at k+1/2; return new level boundaries bottom-up."""
        if k in self.separators:
            return []
        self.separators.add(k)
        starts = []

        def split(block):
            if not block.children:
                starts.append((0, k))
                return Block(k+1, 0)
            i = bisect_right([c.low for c in block.children], k+1) - 1
            right = split(block.children[i])
            if right is None:
                return None
            block.children.insert(i+1, right)
            if len(block.children) <= 3:
                return None
            upper = block.children[2:]
            block.children = block.children[:2]
            starts.append((block.level, upper[0].low-1))
            return Block(upper[0].low, block.level, upper)

        old = self.root
        other = split(old)
        if other is not None:
            self.root = Block(old.low, old.level+1, [old, other])
        return starts


def domain(radius, pivot):
    """Closed upper bounds for x_i-x_j, x_0=0, on the native support."""
    return tuple(tuple(0 if i == j else
                       radius if not pivot and (i == 0 or j == 0) else 2*radius
                       for j in range(5)) for i in range(5))


def constrain(bounds, cut):
    """Incremental all-pairs shortest paths for a single new difference bound."""
    i, j, k = cut
    if bounds[i][j] <= k:
        return bounds
    if bounds[j][i] < -k:
        return None
    return tuple(tuple(min(bounds[u][v], bounds[u][i]+k+bounds[j][v])
                       for v in range(5)) for u in range(5))


def opposite(cut):
    i, j, k = cut
    return (j, i, -k-1)


def side(bounds, cut):
    i, j, k = cut
    if bounds[i][j] <= k:
        return 1
    if -bounds[j][i] > k:
        return -1
    return 0


@lru_cache(maxsize=None)
def leaf_moments(bounds, radius, pivot):
    """Small-instance substitute for the fixed-dimensional lattice sum."""
    moment = [0] * 5

    def extend(x):
        i = len(x)
        if i == 5:
            weight = 2*radius+1-max(x)+min(x) if pivot else 1
            for j, value in enumerate((1, *x[1:])):
                moment[j] += weight*value
            return
        lo = max(x[j]-bounds[j][i] for j in range(i))
        hi = min(x[j]+bounds[i][j] for j in range(i))
        for value in range(lo, hi+1):
            extend((*x, value))

    extend((0,))
    return tuple(moment)


@lru_cache(maxsize=None)
def symbolic_moments(bounds, radius, pivot):
    if pivot:
        # Add y=-a_0. All x_i-y are in [-R,R], including x_0=0.
        # Old distances stay shortest: every old pair already differs by <=2R.
        to_y = [radius + min(row) for row in bounds]
        from_y = [radius + min(col) for col in zip(*bounds)]
        bounds = tuple((*row, t) for row, t in zip(bounds, to_y)) + ((*from_y, 0),)
    return tuple(_moment(bounds, i) for i in range(5))


class Cell:
    def __init__(self, bounds, children, wealth, raw=ZERO):
        self.bounds = bounds
        self.children = list(children)
        self.pending = IDENTITY
        self.wealth = wealth
        self.raw = raw
        self.mass = tuple(wealth * x for x in raw)
        if self.children:
            self.refresh()

    def refresh(self):
        assert self.children and self.pending == IDENTITY
        self.raw = total(c.raw for c in self.children)
        self.mass = total(c.mass for c in self.children)

    def update(self, transform):
        self.mass = affine(self.mass, self.raw, transform)
        if self.children:
            self.pending = compose(transform, self.pending)
        else:
            a, b = transform
            self.wealth = a*self.wealth+b

    def push(self):
        if self.pending != IDENTITY:
            for child in self.children:
                child.update(self.pending)
            self.pending = IDENTITY


class HistoryIndex:
    def __init__(self, radius, pivot, moments=leaf_moments):
        self.radius = radius
        self.pivot = pivot
        self.moments = moments
        self.directions = {d: DirectionTree() for d in DIRECTIONS}
        self.height = 0
        self.root = self.leaf(domain(radius, pivot), 1)
        self.stats = Counter()

    def leaf(self, bounds, wealth):
        return Cell(bounds, [], wealth, self.moments(bounds, self.radius, self.pivot))

    def insert(self, cut):
        i, j, k = cut
        if i > j:
            i, j, k = opposite(cut)
        tree = self.directions[i, j]
        promotions = tree.insert(k)
        if tree.root.level > self.height:
            self.root = Cell(self.root.bounds, [self.root], 0)
            self.height += 1
        for level, threshold in promotions:
            self.stats["leaf cuts" if level == 0 else "B+ promotions"] += 1
            result = self.install(self.root, self.height, level, (i, j, threshold))
            assert len(result) == 1

    def install(self, node, level, target, cut):
        if side(node.bounds, cut):
            return [node]
        if level > target:
            node.push()
            node.children = [new for old in node.children
                             for new in self.install(old, level-1, target, cut)]
            node.refresh()
            return [node]
        lower, upper = (constrain(node.bounds, c) for c in (cut, opposite(cut)))
        assert lower is not None and upper is not None
        if target == 0:
            result = [self.leaf(b, node.wealth) for b in (lower, upper)]
        else:
            node.push()
            left, right = [], []
            for child in node.children:
                s = side(child.bounds, cut)
                assert s, "promotion must already exist below this level"
                (left if s == 1 else right).append(child)
            assert left and right
            self.stats["regrouped internal cells"] += 1
            self.stats["regrouped after gains"] += int(node.mass[0] != node.raw[0])
            result = [Cell(lower, left, 0), Cell(upper, right, 0)]
        assert total(c.mass for c in result) == node.mass
        assert total(c.raw for c in result) == node.raw
        return result

    def range_sum(self, cuts):
        def read(node, carry):
            flags = [side(node.bounds, cut) for cut in cuts]
            if -1 in flags:
                return ZERO
            if 0 not in flags:
                return affine(node.mass, node.raw, carry)
            if node.children:
                next_carry = compose(carry, node.pending)
                return total(read(c, next_carry) for c in node.children)
            bounds = node.bounds
            for cut in cuts:
                bounds = constrain(bounds, cut)
                if bounds is None:
                    return ZERO
            self.stats["temporary leaf intersections"] += 1
            raw = self.moments(bounds, self.radius, self.pivot)
            a, b = carry
            return tuple((a*node.wealth+b)*x for x in raw)

        return read(self.root, IDENTITY)

    def update_range(self, cuts, transform):
        for cut in cuts:
            self.insert(cut)

        def visit(node):
            flags = [side(node.bounds, cut) for cut in cuts]
            if -1 in flags:
                return
            if 0 not in flags:
                node.update(transform)
                return
            assert node.children, "update crosses a permanent leaf"
            node.push()
            for child in node.children:
                visit(child)
            node.refresh()

        visit(self.root)

    def price_score(self, price):
        """Exact max of the four adjusted bids and exit, with smallest-slot ties."""
        winners, score = [], 0
        for i in range(5):
            cuts = [(j, i, price[j]-price[i]-int(j < i)) for j in range(5) if i != j]
            moments = self.range_sum(cuts)
            winners.append(moments[0])
            if i:
                score += moments[i]-price[i]*moments[0]
        return score, winners


def check(radius, pivot, seed):
    rng = Random(seed)
    index = HistoryIndex(radius, pivot)
    limit = 2*radius if pivot else radius
    points = [(0, *p) for p in product(range(-limit, limit+1), repeat=4)]
    base = {p: 2*radius+1-max(p)+min(p) if pivot else 1 for p in points}
    wealth = {p: 1 for p, multiplicity in base.items() if multiplicity > 0}
    scheduled = [(i, j, k) for i, j in DIRECTIONS for k in range(-2*radius, 2*radius)]
    rng.shuffle(scheduled)

    def satisfied(p, cuts):
        return all(p[i]-p[j] <= k for i, j, k in cuts)

    def verify_range(cuts):
        points = (p for p in wealth if satisfied(p, cuts))
        expected = total(tuple(base[p]*wealth[p]*t for t in (1, *p[1:])) for p in points)
        assert index.range_sum(cuts) == expected
        index.stats["moment checks"] += 1

    def verify_prices():
        price = [0] + [rng.randint(-radius, radius) for _ in range(4)]
        winners, score = [0] * 5, 0
        for p, w in wealth.items():
            values = [a-b for a, b in zip(p, price)]
            value = max(values)
            winners[values.index(value)] += base[p]*w
            score += value*base[p]*w
        assert index.price_score(price) == (score, winners)
        index.stats["complete price checks"] += 1

    for step, cut in enumerate(scheduled):
        index.insert(cut)
        if step % 5 == 0:
            # A conjunction of the two neighboring half-integer cuts isolates a tie.
            i, j, k = cut
            cuts = [(i, j, k), (j, i, -k)] if step % 10 == 0 else [cut]
            transform = (rng.randrange(1, 4), rng.randrange(1, 4))
            index.update_range(cuts, transform)
            for p in wealth:
                if satisfied(p, cuts):
                    wealth[p] = transform[0]*wealth[p]+transform[1]
            index.stats["affine range updates"] += 1
        if step % 4 == 0:
            verify_range(())
            verify_range([rng.choice(scheduled), rng.choice(scheduled)])
            verify_prices()
    verify_prices()
    for i, j in DIRECTIONS:
        for k in range(-2*radius, 2*radius+1):
            verify_range([(i, j, k), (j, i, -k)])
    assert index.height >= 3 and index.stats["regrouped after gains"] > 5
    assert index.stats["temporary leaf intersections"] > 0
    index.stats.update({"maximum level": index.height, "distinct lattice points": len(wealth),
                        "initial expert multiplicity": sum(base[p] for p in wealth)})
    return dict(sorted(index.stats.items()))


def power_sum(n, degree):
    if degree == 3:
        return (n*(n+1)//2)**2
    if degree == 4:
        return n*(n+1)*(2*n+1)*(3*n*n+3*n-1)//30
    assert degree == 5
    return n*n*(n+1)**2*(2*n*n+2*n-1)//12


def large_radius(pivot):
    radius = 10**30+7
    n = 2*radius+1
    index = HistoryIndex(radius, pivot, symbolic_moments)
    degree = 5 if pivot else 4

    def maximum_sum(d):
        if pivot:
            # max_i a_i - a_0 on d independent uniformly weighted coordinates.
            return radius*n**d - power_sum(2*radius, d)
        # max(0,max_i x_i) on the box with d independent coordinates.
        return radius*n**d - power_sum(2*radius, d) + power_sum(radius, d)

    tie = [(1, 0, 0), (0, 1, 0)]
    price = [0]*5
    assert index.range_sum(tie) == (n**(degree-1), 0, 0, 0, 0)
    score, winners = index.price_score(price)
    assert score == maximum_sum(degree) and sum(winners) == n**degree
    index.update_range(tie, (3, 2))
    score, winners = index.price_score(price)
    assert score == maximum_sum(degree) + 4*maximum_sum(degree-1)
    assert sum(winners) == n**degree + 4*n**(degree-1)
    return {"radius": radius, "symbolic prices": 2, "isolated equality": True}


if __name__ == "__main__":
    for pivot in (False, True):
        print("pivot" if pivot else "box", check(2, pivot, 317+int(pivot)))
        print("symbolic pivot" if pivot else "symbolic box", large_radius(pivot))
