"""Exact finite checks for the anchored, uniform survivor market.

The general reference solver enumerates demand rows and integer prices. Its
exponential cost is intentional. The separate two-coordinate implementation
keeps an interval per sign and also accepts very large binary-encoded radii.
All comparisons and survivor weights are integers.
"""

from dataclasses import dataclass
from functools import cache
from itertools import permutations, product
from random import Random


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def demand_rows(n, radius, anchor=0):
    choices = (None, *range(1 - radius, radius))
    return tuple((*tail[:anchor], 0, *tail[anchor:])
                 for tail in product(choices, repeat=n - 1))


def utility(row, price, side, denominator=1):
    """Return the scaled utility and the mask of *all* maximizing slots."""
    scores = [(denominator * value - side * p, j)
              for j, (value, p) in enumerate(zip(row, price))
              if value is not None]
    peak = max(score for score, _ in scores)
    return peak, sum(1 << j for score, j in scores if score == peak)


@dataclass
class Quote:
    price: tuple
    values: tuple
    compatible: tuple


class FiniteMarket:
    """Enumerate two fixed-target populations on a supplied integer price grid."""

    def __init__(self, n, radius, anchor=0, prices=None):
        self.n = n
        self.radius = radius
        self.rows = demand_rows(n, radius, anchor)
        self.full = (1 << len(self.rows)) - 1
        self.slots = (1 << n) - 1
        if prices is None:
            prices = ((*tail[:anchor], 0, *tail[anchor:])
                      for tail in product(range(1 - radius, radius), repeat=n - 1))
        self.quotes = tuple(self.quote(price) for price in prices)

    def quote(self, price):
        values, compatible = [], []
        for side in (1, -1):
            evaluations = [utility(row, price, side) for row in self.rows]
            values.append(tuple(peak for peak, _ in evaluations))
            compatible.append(tuple(
                sum(1 << i for i, (_, mask) in enumerate(evaluations)
                    if (mask & good) == mask)
                for good in range(self.slots + 1)))
        return Quote(price, tuple(values), tuple(compatible))

    @cache
    def utility_sums(self, population, index):
        active = tuple(indices(population))
        return tuple(sum(quote.values[index][i] for i in active)
                     for quote in self.quotes)

    def minimizer(self, positive, negative):
        p, m = positive.bit_count(), negative.bit_count()
        assert p and m
        pos_cost = self.utility_sums(positive, 0)
        neg_cost = self.utility_sums(negative, 1)
        # These are P*M times mean positive utility plus mean negative utility.
        best = min(range(len(self.quotes)),
                   key=lambda j: m * pos_cost[j] + p * neg_cost[j])
        return self.quotes[best]

    def survivors(self, quote, positive, negative, positive_labels):
        return (positive & quote.compatible[0][positive_labels],
                negative & quote.compatible[1][self.slots ^ positive_labels])


def exhaustive_tree(n, radius):
    """Check every full label reply at every reachable unresolved state."""
    market = FiniteMarket(n, radius)
    counts = dict(unresolved_states=0, replies=0, both_eliminated=0,
                  terminal_nonempty=0, continuing=0, sharp_mass=0)

    @cache
    def depth(positive, negative):
        counts['unresolved_states'] += 1
        p, m = positive.bit_count(), negative.bit_count()
        quote = market.minimizer(positive, negative)
        longest = 1
        for labels in range(market.slots + 1):
            counts['replies'] += 1
            new_pos, new_neg = market.survivors(quote, positive, negative, labels)
            u, v = new_pos.bit_count(), new_neg.bit_count()
            assert m * u + p * v <= p * m
            assert 4 * u * v <= p * m
            counts['sharp_mass'] += (m * u + p * v == p * m)
            if not (u or v):
                counts['both_eliminated'] += 1
            elif not (u and v):
                counts['terminal_nonempty'] += 1
            else:
                counts['continuing'] += 1
                longest = max(longest, 1 + depth(new_pos, new_neg))
        return longest

    longest = depth(market.full, market.full)
    bound = len(market.rows).bit_length()
    assert len(market.rows) == (2 * radius) ** (n - 1)
    assert longest <= bound
    assert counts['replies'] == counts['unresolved_states'] * (1 << n)
    assert counts['replies'] == sum(counts[k] for k in
                                    ('both_eliminated', 'terminal_nonempty', 'continuing'))
    return n, radius, len(market.rows), longest, bound, counts


def joint_grid(n, radius):
    """Fix p0=0; cap each gap of the sorted prices at the demand diameter."""
    gap = 2 * (radius - 1)
    bound = (n - 1) * gap
    for tail in product(range(-bound, bound + 1), repeat=n - 1):
        price = (0, *tail)
        order = sorted(price)
        if all(hi - lo <= gap for lo, hi in zip(order, order[1:])):
            yield price


def joint_tree(n, radius):
    """Use a single shared price and label reply for all anchors."""
    prices = tuple(joint_grid(n, radius))
    markets = [FiniteMarket(n, radius, t, prices) for t in range(n)]
    initial = tuple((market.full, market.full) for market in markets)
    counts = dict(unresolved_states=0, replies=0, coverage_contradictions=0,
                  all_targets_resolved=0, continuing=0)

    @cache
    def depth(pools):
        counts['unresolved_states'] += 1
        sizes = [(a.bit_count(), b.bit_count()) for a, b in pools]
        overlap = sum(p * m for p, m in sizes)
        total = [0] * len(prices)
        for market, (pos, neg), (p, m) in zip(markets, pools, sizes):
            if p and m:
                pos_cost = market.utility_sums(pos, 0)
                neg_cost = market.utility_sums(neg, 1)
                for j in range(len(prices)):
                    total[j] += m * pos_cost[j] + p * neg_cost[j]
        best = min(range(len(prices)), key=total.__getitem__)
        longest = 1
        for labels in range(1 << n):
            counts['replies'] += 1
            new = tuple(market.survivors(market.quotes[best], pos, neg, labels)
                        for market, (pos, neg) in zip(markets, pools))
            new_sizes = [(a.bit_count(), b.bit_count()) for a, b in new]
            mixed_mass = sum(m * u + p * v
                             for (p, m), (u, v) in zip(sizes, new_sizes))
            remaining = sum(u * v for u, v in new_sizes)
            assert 2 * remaining <= mixed_mass <= overlap
            if any(not (u or v) for u, v in new_sizes):
                counts['coverage_contradictions'] += 1
            elif not remaining:
                counts['all_targets_resolved'] += 1
            else:
                counts['continuing'] += 1
                longest = max(longest, 1 + depth(new))
        return longest

    longest = depth(initial)
    bound = (n * len(markets[0].rows) ** 2).bit_length()
    assert longest <= bound
    assert counts['replies'] == counts['unresolved_states'] * (1 << n)
    assert counts['replies'] == sum(counts[k] for k in
                                    ('coverage_contradictions', 'all_targets_resolved',
                                     'continuing'))
    return n, radius, len(prices), longest, bound, counts


def assignment_dual(weights):
    """Hungarian algorithm on present edges, returning integer max duals."""
    n = len(weights)
    left_potential, right_potential = [0] * (n + 1), [0] * (n + 1)
    matched_left, parent = [0] * (n + 1), [0] * (n + 1)
    for left in range(1, n + 1):
        matched_left[0] = left
        right = 0
        slack = [None] * (n + 1)
        in_tree = [False] * (n + 1)
        while True:
            in_tree[right] = True
            i = matched_left[right]
            delta = None
            for j in range(1, n + 1):
                if in_tree[j]:
                    continue
                w = weights[i - 1][j - 1]
                if w is not None:
                    candidate = -w - left_potential[i] - right_potential[j]
                    if slack[j] is None or candidate < slack[j]:
                        slack[j], parent[j] = candidate, right
                if slack[j] is not None and (delta is None or slack[j] < delta):
                    delta, next_right = slack[j], j
            assert delta is not None, 'sample has no perfect matching'
            for j in range(n + 1):
                if in_tree[j]:
                    left_potential[matched_left[j]] += delta
                    right_potential[j] -= delta
                elif slack[j] is not None:
                    slack[j] -= delta
            right = next_right
            if matched_left[right] == 0:
                break
        while right:
            previous = parent[right]
            matched_left[right] = matched_left[previous]
            right = previous
    alpha = [-u for u in left_potential[1:]]
    beta = [-v for v in right_potential[1:]]
    for j, i in enumerate(matched_left[1:]):
        assert alpha[i - 1] + beta[j] == weights[i - 1][j]
    for i, row in enumerate(weights):
        assert all(w is None or alpha[i] + beta[j] >= w for j, w in enumerate(row))
    return alpha, beta


def close_price_gaps(prices, gap):
    order = sorted(range(len(prices)), key=prices.__getitem__)
    shortened = [0] * len(prices)
    for i, j in zip(order, order[1:]):
        shortened[j] = shortened[i] + min(gap, prices[j] - prices[i])
    return tuple(q - shortened[0] for q in shortened)


def empirical_price(pairs, radius):
    """Minimize a finite uniform paired sample, with no price enumeration."""
    pos, neg = zip(*pairs)
    n = len(pos[0])
    weights = [[max((a + b for a, b in zip(left, right)
                     if a is not None and b is not None), default=None)
                for right in neg] for left in pos]
    # Each sampled pair shares an anchor, so the same-index matching is feasible.
    assert all(weights[i][i] is not None for i in range(len(pairs)))
    alpha, beta = assignment_dual(weights)
    prices = []
    for j in range(n):
        lower = max((row[j] - u for row, u in zip(pos, alpha)
                     if row[j] is not None), default=None)
        upper = min((v - row[j] for row, v in zip(neg, beta)
                     if row[j] is not None), default=None)
        assert lower is None or upper is None or lower <= upper
        prices.append(lower if lower is not None else (upper if upper is not None else 0))
    prices = close_price_gaps(prices, 2 * (radius - 1))
    objective = sum(utility(a, prices, 1)[0] + utility(b, prices, -1)[0]
                    for a, b in pairs)
    assert objective == sum(alpha) + sum(beta)
    return prices, objective


def check_empirical_markets():
    """Check sample pricing by independent enumeration and directional inequalities."""
    rng = Random(1607)

    def pairs(n, radius, k):
        result = []
        for _ in range(k):
            anchor = rng.randrange(n)

            def row():
                return tuple(0 if j == anchor else
                             (None if rng.randrange(3) == 0 else rng.randrange(1 - radius, radius))
                             for j in range(n))

            result.append((row(), row()))
        return result

    def verify(sample, n, radius, exhaustive):
        q, value = empirical_price(sample, radius)
        if exhaustive:
            assert value == min(sum(utility(a, trial, 1)[0] + utility(b, trial, -1)[0]
                                    for a, b in sample) for trial in joint_grid(n, radius))
            weights = [[max((u + v for u, v in zip(a, b)
                             if u is not None and v is not None), default=None)
                        for _, b in sample] for a, _ in sample]
            matching_values = [[weights[i][j] for i, j in enumerate(order)]
                               for order in permutations(range(len(sample)))]
            assert value == max(sum(row) for row in matching_values if None not in row)
        maxima = [(utility(a, q, 1)[1], utility(b, q, -1)[1]) for a, b in sample]
        for labels in range(1 << n):
            count_pos = sum(not (a & ~labels) for a, _ in maxima)
            count_neg = sum(not (b & labels) for _, b in maxima)
            count_pairs = sum(not (a & ~labels or b & labels) for a, b in maxima)
            assert 2 * count_pairs <= count_pos + count_neg <= len(sample)
        assert q[0] == 0 and max(q) - min(q) <= 2 * (radius - 1) * (n - 1)
        return 1 << n

    labels_checked = 0
    for i in range(42):
        n, radius, k = 2 + i % 2, 2 + i % 3, 1 + i % 5
        labels_checked += verify(pairs(n, radius, k), n, radius, exhaustive=True)
    labels_checked += verify(pairs(7, 2 ** 120, 32), 7, 2 ** 120, exhaustive=False)
    return labels_checked


def discrete_derivatives():
    """Check the directional identity, including at nonminimizers and ties."""
    market = FiniteMarket(3, 2)
    populations = [(market.full, market.full), (0b111010, 0b1000111),
                   (market.full, 0b11), (0b1, 0b1000000001)]
    checked = 0
    for pos, neg in populations:
        p, m = pos.bit_count(), neg.bit_count()
        for quote in market.quotes:
            for labels in range(market.slots + 1):
                step = tuple(v + ((labels >> j) & 1)
                             for j, v in enumerate(quote.price))
                shifted = market.quote(step)
                change = 0
                for k, population, weight in [(0, pos, m), (1, neg, p)]:
                    change += weight * sum(shifted.values[k][i] - quote.values[k][i]
                                           for i in indices(population))
                u, v = market.survivors(quote, pos, neg, labels)
                assert change == p * m - m * u.bit_count() - p * v.bit_count()
                checked += 1
    return checked


def mixed_tie_example():
    # At q=0, one positive ties in both slots. The two negatives demand
    # opposite single slots, so any common allocation must split the positive.
    market = FiniteMarket(2, 2)
    pos = 1 << market.rows.index((0, 0))
    neg = (1 << market.rows.index((0, -1))) | (1 << market.rows.index((0, 1)))
    quote = market.minimizer(pos, neg)
    assert quote.price == (0, 0)
    assert utility((0, 0), quote.price, 1)[1] == 0b11
    assert [utility((0, x), quote.price, -1)[1] for x in (-1, 1)] == [0b01, 0b10]


def check_half_grid():
    """For every nonempty pair of 2D, R=2 pools, compare half-grid prices."""
    market = FiniteMarket(2, 2)
    checked = 0
    for pos in range(1, market.full + 1):
        for neg in range(1, market.full + 1):
            p, m = pos.bit_count(), neg.bit_count()
            quote = market.minimizer(pos, neg)
            value = (m * sum(quote.values[0][i] for i in indices(pos))
                     + p * sum(quote.values[1][i] for i in indices(neg)))
            for q in range(-5, 6):
                price = (0, q)
                doubled = sum(
                    weight * sum(utility(market.rows[i], price, side, 2)[0]
                                 for i in indices(population))
                    for weight, side, population in ((m, 1, pos), (p, -1, neg)))
                assert doubled >= 2 * value
                checked += 1
    return checked


@dataclass(frozen=True)
class IntervalPool:
    """The optional singleton and all remaining two-slot demand differences."""
    singleton: bool
    low: int
    high: int

    def count(self):
        return int(self.singleton) + max(0, self.high - self.low + 1)

    def suffix(self, lower):
        return max(0, self.high - max(self.low, lower) + 1)

    def filter(self, q, side, anchor_label, other_label):
        anchor_ok, other_ok = anchor_label == side, other_label == side
        # The two utilities are zero and d-side*q. A mixed reply excludes ties.
        low, high = self.low, self.high
        if anchor_ok and not other_ok:
            high = min(high, side * q - 1)
        if other_ok and not anchor_ok:
            low = max(low, side * q + 1)
        if not (anchor_ok or other_ok):
            low, high = 1, 0
        return IntervalPool(self.singleton and anchor_ok, low, high)


def interval_price(pos, neg, radius):
    """Find the first integer whose discrete objective slope is nonnegative."""
    low, high = 1 - radius, radius - 1
    p, m = pos.count(), neg.count()
    assert p and m
    while low < high:
        q = (low + high) // 2
        difference = p * neg.suffix(-q) - m * pos.suffix(q + 1)
        if difference >= 0:
            high = q
        else:
            low = q + 1
    return low


def check_interval_tree(radius):
    """Cross-check both representations on every reached two-coordinate state."""
    market = FiniteMarket(2, radius)
    full = IntervalPool(True, 1 - radius, radius - 1)
    checked = 0

    @cache
    def visit(pos, neg, pos_bits, neg_bits):
        nonlocal checked
        assert pos.count() == pos_bits.bit_count() and neg.count() == neg_bits.bit_count()
        if not (pos.count() and neg.count()):
            return
        q = interval_price(pos, neg, radius)
        quote = market.minimizer(pos_bits, neg_bits)
        assert (0, q) == quote.price
        for labels in range(4):
            signs = tuple(1 if (labels >> j) & 1 else -1 for j in (0, 1))
            opponents = market.survivors(quote, pos_bits, neg_bits, labels)
            visit(pos.filter(q, 1, *signs), neg.filter(q, -1, *signs), *opponents)
            checked += 1

    visit(full, full, market.full, market.full)
    return checked


def constant_reply_trace(radius):
    """Run the R-step cap example. One quote history resolves both targets."""
    full = IntervalPool(True, 1 - radius, radius - 1)
    pos, neg = full, full
    other_pos, other_neg = full, full
    queries = 0
    while pos.count() and neg.count():
        p, m = pos.count(), neg.count()
        q = interval_price(pos, neg, radius)
        pos = pos.filter(q, 1, 1, -1)
        neg = neg.filter(q, -1, 1, -1)
        # For target 2, swapping the coordinates gives the price difference -q.
        other_pos = other_pos.filter(-q, 1, -1, 1)
        other_neg = other_neg.filter(-q, -1, -1, 1)
        assert m * pos.count() + p * neg.count() <= p * m
        queries += 1
    assert pos.count() and other_neg.count() and not (neg.count() or other_pos.count())
    assert queries <= (2 * radius).bit_length()
    return queries


if __name__ == '__main__':
    mixed_tie_example()
    print('price 0 with required 1/2-1/2 split: passed')
    print('integer directional identities:', discrete_derivatives())
    print('integer optimum vs half-grid comparisons:', check_half_grid())
    for size in ((1, 3), (2, 3), (3, 2), (3, 3), (4, 2)):
        n, r, rows, depth, bound, stats = exhaustive_tree(*size)
        print(f'N={n} R={r} rows/side={rows} depth={depth} bound={bound}', stats)
    for size in ((2, 3), (3, 2), (3, 3)):
        n, r, prices, depth, bound, stats = joint_tree(*size)
        print(f'joint N={n} R={r} prices={prices} depth={depth} bound={bound}', stats)
    print('43 explicit sample markets; checked replies:', check_empirical_markets())
    print('2D interval/finite replies checked:', [check_interval_tree(r) for r in (2, 4, 7)])
    for radius in (1, 2, 7, 32, 1024, 2 ** 60):
        rounds = constant_reply_trace(radius)
        print(f'constant (+,-), R={radius}: both targets resolved in {rounds} calls')
