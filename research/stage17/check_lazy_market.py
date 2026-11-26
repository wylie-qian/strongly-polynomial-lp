"""Exact checks for a recursively funded, lazily rounded two-item market."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
import json


C = F(3, 65536)
ETA = F(35, 512)
MESH = 1 << 26
TAU = F(1, MESH)
DEPTH = 2
DIM = DEPTH + 2
PRICES = list(product(range(-2, 3), repeat=2))


def identity():
    return tuple(tuple(int(i == j) for j in range(DIM)) for i in range(DIM))


def product_matrix(left, right):
    if left == identity():
        return right
    if right == identity():
        return left
    cols = tuple(zip(*right))
    return tuple(tuple(sum(a * b for a, b in zip(row, col) if a and b)
                       for col in cols) for row in left)


def apply(matrix, vector):
    return tuple(sum(a * b for a, b in zip(row, vector) if a and b)
                 for row in matrix)


def roundup(value):
    value = F(value) * MESH
    return F(-(-value.numerator // value.denominator), MESH)


def step_matrix(depth, gain=None, *, floor=True):
    matrix = [list(row) for row in identity()]
    matrix[depth] = [0] * DIM
    matrix[depth + 1] = [0] * DIM
    if gain is None:
        matrix[depth][depth] = 1 - C
        matrix[depth + 1][depth] = C
    else:
        matrix[depth][depth] = 1 + ETA * gain
        matrix[depth][depth + 1] = 1
    if floor:
        matrix[depth][-1] = TAU
        matrix[depth + 1][-1] = TAU
    return tuple(map(tuple, matrix))


class Node:
    """Finite fixed partition. Every nonempty node holds a common lazy map."""

    def __init__(self, experts, ids, axis=0):
        self.ids = tuple(ids)
        self.lazy = identity()
        self.experts = experts
        self.children = []
        if len(ids) > 1:
            order = sorted(ids, key=lambda i: experts[i][axis])
            mid = len(order) // 2
            self.children = [Node(experts, half, (axis + 1) % 2)
                             for half in (order[:mid], order[mid:])]
        else:
            self.vector = (F(1),) + (TAU,) * DEPTH + (F(1),)
        self.refresh()

    def refresh(self):
        if self.children:
            moments = [tuple(a + b for a, b in zip(left, right))
                       for left, right in zip(self.children[0].moments,
                                              self.children[1].moments)]
        else:
            point = self.experts[self.ids[0]]
            moments = [tuple(k * w for w in self.vector) for k in (1, *point)]
        self.moments = [apply(self.lazy, v) for v in moments]

    def install(self, matrix, stats):
        if matrix == identity():
            return
        if self.children:
            exact = product_matrix(matrix, self.lazy)
            self.lazy = tuple(tuple(roundup(v) for v in row) for row in exact)
            stats["positive_matrix_roundings"] += sum(
                x > y for a, b in zip(self.lazy, exact) for x, y in zip(a, b))
        else:
            exact = apply(matrix, self.vector)
            self.vector = tuple(roundup(v) for v in exact)
            stats["positive_leaf_roundings"] += sum(x > y for x, y in zip(self.vector, exact))
        self.refresh()

    def push(self, stats):
        for child in self.children:
            child.install(self.lazy, stats)
        self.lazy = identity()

    def update(self, labels, transforms, stats):
        values = {labels[i] for i in self.ids}
        if len(values) == 1:
            self.install(transforms[values.pop()], stats)
        else:
            self.push(stats)
            for child in self.children:
                child.update(labels, transforms, stats)
            self.refresh()

    def read(self, incoming, output):
        carry = product_matrix(incoming, self.lazy)
        if self.children:
            for child in self.children:
                child.read(carry, output)
        else:
            output[self.ids[0]] = apply(carry, self.vector)

    def bid(self, depth, winners, price, sign, incoming):
        options = {winners[i] for i in self.ids}
        if len(options) == 1:
            winner = options.pop()
            if winner == -1:
                return 0
            wealth = apply(incoming, self.moments[0])[depth]
            first = apply(incoming, self.moments[winner + 1])[depth]
            return first - sign * price[winner] * wealth
        carry = product_matrix(incoming, self.lazy)
        return sum(child.bid(depth, winners, price, sign, carry) for child in self.children)


def run():
    stats = Counter()
    signs = (1, -1)
    # Different bid ranges break the all-zero symmetric price trajectory.
    groups = {1: list(product(range(-1, 3), range(-2, 3))),
              -1: list(product(range(-2, 2), range(-2, 3)))}
    roots = {h: Node(points, list(range(len(points)))) for h, points in groups.items()}
    ideal = {h: [(F(1),) + (F(0),) * DEPTH + (F(1),) for _ in points]
             for h, points in groups.items()}
    distinct = set()

    def snapshot():
        result = {h: {} for h in signs}
        for h in signs:
            roots[h].read(identity(), result[h])
        return result

    def proposal(depth, feedback):
        view = snapshot()
        values = {}
        for price in PRICES:
            scalar = aggregated = 0
            for h in signs:
                winners = []
                for i, bid in enumerate(groups[h]):
                    utilities = [0] + [a - h * p for a, p in zip(bid, price)]
                    best = max(utilities)
                    winners.append(utilities.index(best) - 1)
                    scalar += view[h][i][depth] * best
                aggregated += roots[h].bid(depth, winners, price, h, identity())
            assert aggregated == scalar
            stats["exact_market_comparisons"] += 1
            values[price] = scalar
        assert snapshot() == view
        price = min(PRICES, key=lambda p: (values[p], p))
        distinct.add(price)
        gains = {}
        for h in signs:
            gains[h] = []
            for bid in groups[h]:
                vals = [0] + [a - h * p for a, p in zip(bid, price)]
                labels = [0] + [h * z for z in feedback]
                gains[h].append(min(z for x, z in zip(vals, labels) if x == max(vals)))
        assert sum(view[h][i][depth] * g for h in signs
                   for i, g in enumerate(gains[h])) <= 0
        return gains

    def evolve(depth, gains=None):
        keys = (None,) if gains is None else (-1, 0, 1)
        matrices = {g: step_matrix(depth, g) for g in keys}
        perfect = {g: step_matrix(depth, g, floor=False) for g in keys}
        for h in signs:
            labels = [None] * len(groups[h]) if gains is None else gains[h]
            roots[h].update(labels, matrices, stats)
            ideal[h] = [apply(perfect[g], v) for g, v in zip(labels, ideal[h])]
        view = snapshot()
        for h in signs:
            for i, expected in enumerate(ideal[h]):
                assert all(a >= b for a, b in zip(view[h][i], expected))

    directions = tuple(product((-1, 0, 1), repeat=2))

    def probes(depth, seed):
        if depth == DEPTH:
            return
        for j in range(3):
            gains = proposal(depth, directions[(seed + 4 * j) % len(directions)])
            evolve(depth)
            probes(depth + 1, seed + 2 * j + 1)
            evolve(depth, gains)
            stats["settled_probes"] += 1

    probes(0, 1)
    final = snapshot()
    total = sum(v[0] for h in signs for v in final[h].values())
    initial = sum(map(len, groups.values()))
    ideal_total = sum(v[0] for h in signs for v in ideal[h])
    assert ideal_total <= initial and ideal_total < total < 2 * initial
    assert stats["positive_matrix_roundings"] > 0 and stats["positive_leaf_roundings"] > 0
    return dict(sorted(stats.items())) | {
        "experts": initial, "distinct_prices": len(distinct),
        "ideal_final_wealth": float(ideal_total), "rounded_final_wealth": float(total)}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
