"""Frozen uniform-on-leaves dyadic priors over a wide integer interval."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import accumulate
from random import Random


def gap_parts(a, b):
    """Return the dyadic split point, or None for a single aligned interval."""
    assert a < b
    width = b-a
    if not width & (width-1) and not a & (width-1):
        return None
    bit = (a ^ (b-1)).bit_length()-1
    return ((a >> bit)+1) << bit


def gap_count(a, b):
    if a == b:
        return 0
    middle = gap_parts(a, b)
    return 1 if middle is None else (middle-a).bit_count()+(b-middle).bit_count()


def select_bit(mask, rank):
    """The zero-based rank among the set bits, from least to most significant."""
    assert 0 <= rank < mask.bit_count()
    low, high = 0, mask.bit_length()-1
    while low < high:
        mid = (low+high)//2
        if (mask & ((1 << (mid+1))-1)).bit_count() > rank:
            high = mid
        else:
            low = mid+1
    return low


def gap_leaf(a, b, rank):
    middle = gap_parts(a, b)
    if middle is None:
        assert rank == 0
        return a, b
    left, right = middle-a, b-middle
    if rank < left.bit_count():
        bit = select_bit(left, rank)
        first = a+(left & ((1 << bit)-1))
    else:
        bit = select_bit(right, right.bit_count()-1-(rank-left.bit_count()))
        first = middle+((right >> (bit+1)) << (bit+1))
    return first, first+(1 << bit)


def gap_prefix(a, b, x, bits):
    """Unnormalized mass of [a,x] with x excluded, for a <= x <= b."""
    if x == b:
        return F(gap_count(a, b))
    left = (x ^ (a-1)).bit_length()-1 if a else bits
    right = (x ^ b).bit_length()-1 if b < (1 << bits) else bits
    width = 1 << min(left, right)
    start = x & -width
    return gap_count(a, start)+F(x-start, width)


@dataclass(frozen=True, slots=True)
class Node:
    key: int
    left: 'Node | None'
    right: 'Node | None'
    height: int
    first: int
    last: int
    count: int  # marked singleton and internal gap leaves from first to last


def height(n):
    return n.height if n else 0


def node(k, left, right):
    count = 1
    if left:
        count += left.count+gap_count(left.last+1, k)
    if right:
        count += gap_count(k+1, right.first)+right.count
    return Node(k, left, right, 1+max(height(left), height(right)),
                left.first if left else k, right.last if right else k, count)


def rotate_left(n):
    r = n.right
    return node(r.key, node(n.key, n.left, r.left), r.right)


def rotate_right(n):
    l = n.left
    return node(l.key, l.left, node(n.key, l.right, n.right))


def insert(n, k):
    if n is None:
        return node(k, None, None)
    if k == n.key:
        return n
    if k < n.key:
        l = insert(n.left, k)
        if l is n.left:
            return n
        result = node(n.key, l, n.right)
        if height(l)-height(n.right) > 1:
            if height(l.right) > height(l.left):
                result = node(n.key, rotate_left(l), n.right)
            return rotate_right(result)
        return result
    r = insert(n.right, k)
    if r is n.right:
        return n
    result = node(n.key, n.left, r)
    if height(r)-height(n.left) > 1:
        if height(r.left) > height(r.right):
            result = node(n.key, n.left, rotate_right(r))
        return rotate_left(result)
    return result


def subtree_leaf(n, rank):
    while True:
        if n.left:
            left = n.left
            if rank < left.count:
                n = left
                continue
            rank -= left.count
            gap = gap_count(left.last+1, n.key)
            if rank < gap:
                return gap_leaf(left.last+1, n.key, rank)
            rank -= gap
        if rank == 0:
            return n.key, n.key+1
        rank -= 1
        right = n.right
        gap = gap_count(n.key+1, right.first)
        if rank < gap:
            return gap_leaf(n.key+1, right.first, rank)
        rank -= gap
        n = right


def subtree_prefix(n, x, bits):
    total = 0
    while True:
        left = n.left
        if x <= n.key:
            if left is None:
                return F(total)
            if x <= left.last+1:
                n = left
                continue
            return total+left.count+gap_prefix(left.last+1, n.key, x, bits)
        if left:
            total += left.count+gap_count(left.last+1, n.key)
        total += 1
        right = n.right
        if not right:
            return F(total)
        if x <= right.first:
            return total+gap_prefix(n.key+1, right.first, x, bits)
        total += gap_count(n.key+1, right.first)
        n = right


@dataclass(frozen=True, slots=True)
class Prior:
    bits: int
    root: Node | None = None

    @property
    def size(self):
        return 1 << self.bits

    def mark(self, value):
        assert 0 <= value < self.size
        return Prior(self.bits, insert(self.root, value))

    def leaves(self):
        r = self.root
        return 1 if r is None else gap_count(0, r.first)+r.count+gap_count(r.last+1, self.size)

    def at_rank(self, rank):
        r = self.root
        assert 0 <= rank < self.leaves()
        if r is None:
            return 0, self.size
        lead = gap_count(0, r.first)
        if rank < lead:
            return gap_leaf(0, r.first, rank)
        rank -= lead
        if rank < r.count:
            return subtree_leaf(r, rank)
        return gap_leaf(r.last+1, self.size, rank-r.count)

    def cdf(self, x):
        """Probability of integers strictly below x."""
        assert 0 <= x <= self.size
        r = self.root
        if r is None:
            return F(x, self.size)
        if x <= r.first:
            amount = gap_prefix(0, r.first, x, self.bits)
        elif x <= r.last+1:
            amount = gap_count(0, r.first)+subtree_prefix(r, x, self.bits)
        else:
            amount = gap_count(0, r.first)+r.count+gap_prefix(r.last+1, self.size, x, self.bits)
        return amount/self.leaves()

    def quantile(self, p):
        """Least x with inclusive cumulative mass at least p, with quantile(0)=0."""
        assert 0 <= p <= 1
        if p == 0:
            return 0
        target = p*self.leaves()
        rank = -(-target.numerator//target.denominator)-1
        lo, hi = self.at_rank(rank)
        offset = (target-rank)*(hi-lo)
        return lo-1-(-offset.numerator//offset.denominator)



def packet_quantiles(prior, intervals, buckets):
    """Select market cuts for positive densities on overlapping half-open ranges.

    A local packet contributes its cash density times its other projected
    interval masses. Only the two endpoints and that product enter this scan.
    """
    assert buckets >= 1
    events = Counter()
    for a, b, density in intervals:
        assert 0 <= a < b <= prior.size and density >= 0
        events[a] += density
        events[b] -= density
    endpoints = sorted(events)
    if not endpoints:
        return []
    spans = []
    active = F(0)
    for a, b in zip(endpoints, endpoints[1:]):
        active += events[a]
        if active:
            start = prior.cdf(a)
            spans.append((start, active, active*(prior.cdf(b)-start)))
    total = sum(mass for _, _, mass in spans)
    cuts, cumulative, rank = [], F(0), 1
    for start, density, mass in spans:
        while rank <= buckets and rank*total <= buckets*(cumulative+mass):
            wanted = F(rank, buckets)*total-cumulative
            x = prior.quantile(start+wanted/density)
            if not cuts or cuts[-1] != x:
                cuts.append(x)
            rank += 1
        cumulative += mass
    return cuts

def plain(a, b, marked):
    if b-a == 1 or not any(a <= x < b for x in marked):
        return [(a,b)]
    mid = (a+b)//2
    return plain(a, mid, marked)+plain(mid, b, marked)


def check():
    rng = Random(2306)
    counts = {'partitions': 0, 'cdf': 0, 'quantiles': 0, 'frozen': 0, 'wide': 0, 'mixtures': 0}
    for bits, masks in ((3, range(256)), (5, [rng.getrandbits(32) for _ in range(50)])):
        size = 1 << bits
        for mask in masks:
            marks = [j for j in range(size) if mask >> j & 1]
            rng.shuffle(marks)
            prior = Prior(bits)
            snapshots = [((), prior)]
            for i, x in enumerate(marks, 1):
                prior = prior.mark(x)
                if i % 3 == 0:
                    snapshots.append((tuple(marks[:i]), prior))
            leaves = plain(0, size, marks)
            assert [prior.at_rank(i) for i in range(prior.leaves())] == leaves
            weights = [F(1, (b-a)*len(leaves)) for a,b in leaves for _ in range(a,b)]
            cumul = list(accumulate(weights, initial=F(0)))
            assert [prior.cdf(x) for x in range(size+1)] == cumul
            for x in range(size):
                for p in (cumul[x+1], (cumul[x]+cumul[x+1])/2):
                    assert prior.quantile(p) == x
                    counts['quantiles'] += 1
            for old_marks, snapshot in snapshots:
                old = plain(0, size, old_marks)
                assert old == [snapshot.at_rank(i) for i in range(snapshot.leaves())]
                counts['frozen'] += 1
            counts['partitions'] += 1
            counts['cdf'] += size+1
    for bits in (93, 481, 4099):
        prior = Prior(bits)
        for _ in range(80):
            prior = prior.mark(rng.getrandbits(bits))
        for _ in range(120):
            p = F(rng.randrange(1,10**9+1), 10**9)
            x = prior.quantile(p)
            assert prior.cdf(x) < p <= prior.cdf(x+1)
            counts['wide'] += 1
    for bits in (6, 305):
        prior = Prior(bits)
        size = prior.size
        for _ in range(45):
            prior = prior.mark(rng.randrange(size))
        for _ in range(80):
            intervals = []
            for _ in range(14):
                a = rng.randrange(size)
                b = min(size, a+1+rng.randrange(size))
                density = F(rng.randrange(15), 2**rng.randrange(8))
                intervals.append((a, b, density))
            # A very heavy singleton checks coalescing of repeated cuts.
            x = rng.randrange(size)
            intervals.append((x, x+1, F(size)))
            buckets = rng.randrange(1,12)
            def prefix(t):
                return sum(d*(prior.cdf(min(t,b))-prior.cdf(a))
                           for a,b,d in intervals if a < t)
            cuts = packet_quantiles(prior, intervals, buckets)
            total = prefix(size)
            thresholds = [F(j,buckets)*total for j in range(1,buckets+1)]
            assert all(any(prefix(x) < t <= prefix(x+1) for x in cuts) for t in thresholds)
            assert all(any(prefix(x) < t <= prefix(x+1) for t in thresholds) for x in cuts)
            assert cuts == sorted(set(cuts))
            counts['mixtures'] += 1
    return counts


if __name__ == '__main__':
    print(check())
