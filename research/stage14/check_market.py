"""Exact cut-and-scaling solvers for signed markets with outside options.

Run from the repository root: python3 research/stage14/check_market.py
Input options are (zero-based coordinate, sign, effective bid). Weights, effective
bids and the symmetric price bound can be rational. One group lists every bid
of one expert type and has its total wealth; repeated slots are permitted.
The alternative solve_with_oracle entry point accepts only a one-sided value
callback, dimension, box bound and width; no explicit expert list is required.
"""
from collections import defaultdict, deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
import json
from math import lcm
from random import Random

if __package__:
    from .cell_capacity import cell_neighborhood_capacities
    from .market_capacity import neighborhood_capacities
else:
    from cell_capacity import cell_neighborhood_capacities
    from market_capacity import neighborhood_capacities


@dataclass
class Market:
    n: int
    unit: int
    bound: int
    groups: tuple
    terms: tuple
    lex: tuple
    priority: int


def prepare(n, groups, bound):
    """Rescale prices and wealth exactly; all further cut arithmetic is integral."""
    bound = Fraction(bound)
    groups = [(Fraction(weight), [(i, h, Fraction(b)) for i, h, b in options])
              for weight, options in groups]
    if n < 1 or bound < 0 or any(weight <= 0 for weight, _ in groups):
        raise ValueError("invalid dimension, price box or wealth")
    if any(h not in (-1, 1) or not 0 <= i < n
           for _, opts in groups for i, h, _ in opts):
        raise ValueError("invalid signed slot")
    unit = lcm(bound.denominator, *(b.denominator for _, opts in groups for _, _, b in opts))
    wealth_unit = lcm(*(w.denominator for w, _ in groups))
    box = int(bound * unit)
    priority, lex = encoding(n, box)
    simple, terms = [], []
    for wealth, options in groups:
        w = int(wealth_unit * wealth)
        opts = tuple((i, h, int(b * unit)) for i, h, b in options)
        simple.append((w, opts))
        slots = tuple((2 * i + (h == -1), b) for i, h, b in opts)
        terms.append((w, -1, slots))
        terms.append((w, 1, tuple((j ^ 1, b) for j, b in slots)))
    return Market(n, unit, box, tuple(simple), tuple(terms), lex, priority)


def encoding(n, bound):
    base = 4 * bound + 1
    lex = tuple(c for i in range(n) for c in (base ** (n - 1 - i), -base ** (n - 1 - i)))
    return base ** n, lex


def lifted_value(market, z):
    primary = sum(w * max([0] + [b + slope * z[j] for j, b in options])
                  for w, slope, options in market.terms)
    return market.priority * primary + sum(c * a for c, a in zip(market.lex, z))


def original_key(market, price_twice):
    """Twice the original objective in common integer units, then the price vector."""
    value = sum(w * max([0] + [2 * b - h * price_twice[i] for i, h, b in opts])
                for w, opts in market.groups)
    return value, tuple(price_twice)


def threshold_terms(options, z, slope, step):
    """Return the constant and weighted ORs of selected or unselected coordinates."""
    jump = slope * step
    positive_or = jump > 0
    base_shift = min(jump, 0)
    best = {}
    for j, b in options:
        high = b + slope * z[j] + max(jump, 0)
        best[j] = max(best.get(j, high), high)
    # Every option can always attain at least its lower value. Outside is fixed.
    baseline = max([0] + [b + slope * z[j] + base_shift for j, b in options])
    previous = baseline
    terms = []
    for level in sorted({v for v in best.values() if v > baseline}):
        active = tuple(sorted(j for j, v in best.items() if v >= level))
        terms.append((positive_or, active, level - previous))
        previous = level
    return baseline, terms


def minimum_cut(vertices, edges, source, sink):
    """Edmonds–Karp with integer capacities; return flow and source side."""
    adj = [dict() for _ in range(vertices)]
    for u, v, cap in edges:
        adj[u][v] = adj[u].get(v, 0) + cap
        adj[v].setdefault(u, 0)
    flow = 0
    while True:
        parent = {source: source}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v, cap in adj[u].items():
                if cap and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            return flow, parent.keys()
        path = []
        v = sink
        while v != source:
            u = parent[v]
            path.append((u, v))
            v = u
        augment = min(adj[u][v] for u, v in path)
        for u, v in path:
            adj[u][v] -= augment
            adj[v][u] += augment
        flow += augment


def explicit_capacities(market, z, step):
    loss, gain = defaultdict(int), defaultdict(int)
    for w, slope, options in market.terms:
        _, terms = threshold_terms(options, z, slope, step)
        for positive_or, support, gap in terms:
            weights = gain if positive_or else loss
            weights[support] += w * gap
    return loss, gain


def best_neighbor(z, step, box, value, loss, gain, priority, lex):
    """Minimize on a signed binary neighborhood using its exact total change."""
    d = len(z)
    source, sink = d, d + 1
    # -w * all_selected equals w * any_omitted minus w.
    constant = value - priority * sum(loss.values())
    finite, hard = [], []
    for j, c in enumerate(lex):
        unary = step * c
        if unary >= 0:
            finite.append((j, sink, unary))
        else:
            constant += unary
            finite.append((source, j, -unary))
        low, high = box[j]
        if not low <= z[j] + step <= high:
            hard.append((j, sink))

    aux = sink + 1
    for positive_or, weights in ((True, gain), (False, loss)):
        for support, gap in sorted(weights.items()):
            cap = priority * gap
            if positive_or:
                finite.append((aux, sink, cap))
                hard.extend((j, aux) for j in support)
            else:
                finite.append((source, aux, cap))
                hard.extend((aux, j) for j in support)
            aux += 1
    infinity = 1 + sum(cap for _, _, cap in finite)
    flow, reachable = minimum_cut(aux, finite + [(u, v, infinity) for u, v in hard],
                                  source, sink)
    candidate = tuple(a + step * (j in reachable) for j, a in enumerate(z))
    value = constant + flow
    assert all(low <= a <= high for a, (low, high) in zip(candidate, box))
    return value, candidate


def exhaustive_neighbor(audit_value, z, step, box):
    options = [(a, a + step) if low <= a + step <= high else (a,)
               for a, (low, high) in zip(z, box)]
    return min(audit_value(point) for point in product(*options))


def scaled_search(n, bound, capacity_at, primary_at_zero, audit_value=None):
    d = 2 * n
    priority, lex = encoding(n, bound)
    z = (0,) * d
    value = priority * primary_at_zero
    cuts = updates = 0
    # On the preceding grid (2*step), 0 is the only feasible box point.
    step = 1 << max(0, bound.bit_length() - 1)
    while step:
        # This box stays centered on the previous coarse optimum for the full
        # current scale, including both neighborhood directions and the audit.
        box = [(max(-bound, a - d * step), min(bound, a + d * step)) for a in z]
        while True:
            choices = []
            for signed_step in (step, -step):
                loss, gain = capacity_at(z, signed_step)
                result = best_neighbor(z, signed_step, box, value, loss, gain, priority, lex)
                if audit_value is not None:
                    assert result[0] == audit_value(result[1])
                    assert result[0] == exhaustive_neighbor(audit_value, z, signed_step, box)
                choices.append(result)
            cuts += 2
            next_value, point = min(choices)
            if next_value == value:
                break
            assert next_value < value
            z, value = point, next_value
            updates += 1
        step //= 2
    p = tuple(z[2*i] - z[2*i + 1] for i in range(n))
    primary, remainder = divmod(value - sum(lex[2*i] * xi for i, xi in enumerate(p)),
                                priority)
    assert remainder == 0
    return (primary, p), cuts, updates


def solve(market, audit=False):
    def capacities(z, step):
        return explicit_capacities(market, z, step)

    zero_value = lifted_value(market, (0,) * (2 * market.n)) // market.priority
    verify = (lambda z: lifted_value(market, z)) if audit else None
    return scaled_search(market.n, market.bound, capacities, zero_value, verify)


def solve_with_oracle(n, bound, width, value, audit_value=None):
    """Use only G at independent integer slot prices, including outside the box.

    G must use common integer wealth and bid units, and width must bound the
    number of slots per expert. The optional independent audit is test-only.
    The returned key holds twice the primary value, then twice the prices.
    """
    swap = tuple(i ^ 1 for i in range(2*n))

    def capacities(z, step):
        return neighborhood_capacities(value, z, step, width, swap)

    return scaled_search(n, bound, capacities, 2 * value((0,) * (2*n)), audit_value)


def solve_with_cells(n, bound, scan_cells, audit_value=None):
    """scan_cells() supplies (signed slots, local integer value) on each scan."""
    swap = tuple(j ^ 1 for j in range(2 * n))
    zero = sum(value((0,) * len(slots)) for slots, value in scan_cells())
    def capacities(z, step):
        return cell_neighborhood_capacities(scan_cells(), z, step, swap)
    return scaled_search(n, bound, capacities, 2 * zero, audit_value)


def check_cells(market, audit=False):
    cells = []
    for wealth, options in market.groups:
        bids = {}
        for i, h, bid in options:
            j = 2 * i + (h == -1)
            bids[j] = max(bids.get(j, bid), bid)
        def local(prices, values=tuple(bids.values()), weight=wealth):
            return weight * max([0] + [b - p for b, p in zip(values, prices)])
        cells.append((tuple(bids), local))
    verify = (lambda z: lifted_value(market, z)) if audit else None
    return solve_with_cells(market.n, market.bound, lambda: iter(cells), verify)


def run_oracle_check(market, audit=False):
    queries = 0

    def value(prices):
        nonlocal queries
        queries += 1
        return sum(w * max([0] + [b - prices[2*i + (h == -1)] for i, h, b in opts])
                   for w, opts in market.groups)

    verify = (lambda z: lifted_value(market, z)) if audit else None
    width = max((len(opts) for _, opts in market.groups), default=0)
    key, cuts, moves = solve_with_oracle(market.n, market.bound, width, value, verify)
    return key, cuts, moves, queries


def small_cases():
    # Fractional optimum, a mixed-sign tie, lexicographic box faces and zero width.
    yield prepare(2, [(1, [(0, 1, 1), (0, -1, 0)]),
                      (1, [(1, -1, 1), (1, 1, 0)]),
                      (2, [(0, 1, 0), (1, -1, 0)])], 2)
    yield prepare(2, [(Fraction(1, 3), [(0, 1, 0), (1, -1, 0)])], 2)
    yield prepare(2, [(1, []), (2, [(1, 1, 3), (1, 1, -1)])], 0)
    yield prepare(1, [], 2)
    yield prepare(1, [(3, [(0, 1, 9), (0, -1, -8)])], 9)
    rng = Random(11272026)
    for n, count in ((1, 18), (2, 32), (3, 10)):
        for _ in range(count):
            groups = []
            for _ in range(rng.randint(2, 6)):
                threshold = rng.choice((0, 1, -1, Fraction(1, 2)))
                opts = [(rng.randrange(n), rng.choice((-1, 1)),
                         rng.randint(-2, 2) - threshold) for _ in range(4)]
                groups.append((Fraction(rng.randint(1, 5), rng.randint(1, 3)), opts))
            yield prepare(n, groups, rng.choice((1, 2)))


def main():
    cases = cuts = updates = points = 0
    oracle_cuts = oracle_moves = queries = 0
    for market in small_cases():
        key, count, moves = solve(market, audit=True)
        recovered, value_cuts, value_moves, value_calls = run_oracle_check(market, audit=True)
        assert check_cells(market, audit=True)[0] == key
        grid = range(-2 * market.bound, 2 * market.bound + 1)
        expected = min(original_key(market, p) for p in product(grid, repeat=market.n))
        assert key == recovered == expected
        cases += 1
        cuts += count
        updates += moves
        points += len(grid) ** market.n
        oracle_cuts += value_cuts
        oracle_moves += value_moves
        queries += value_calls

    # Paired singleton constraints force the unique zero-cost price on every axis.
    # A four-slot expert with both signs also has utility zero at that price.
    radius = 2 ** 40
    target = (radius - 7, -(radius // 3))
    groups = [(1, [(i, h, h * t)]) for i, t in enumerate(target) for h in (-1, 1)]
    groups.append((Fraction(7, 5), [(i, h, h * t)
                                    for i, t in enumerate(target) for h in (-1, 1)]))
    large = prepare(2, groups, radius)
    key, large_cuts, large_moves = solve(large)
    recovered, large_oracle_cuts, large_oracle_moves, large_queries = run_oracle_check(large)
    assert check_cells(large)[0] == key
    assert key == recovered == (0, tuple(2 * t for t in target))
    print(json.dumps({"seed": 11272026, "small_markets": cases,
                      "exhaustive_original_grid_points": points,
                      "neighborhood_cuts_checked_by_enumeration": cuts,
                      "small_strict_updates": updates,
                      "small_value_oracle_cuts_checked_by_enumeration": oracle_cuts,
                      "small_value_oracle_strict_updates": oracle_moves,
                      "small_one_sided_value_queries": queries,
                      "large_bound": radius, "large_unique_price": target,
                      "large_cuts": large_cuts, "large_strict_updates": large_moves,
                      "large_value_oracle_cuts": large_oracle_cuts,
                      "large_value_oracle_strict_updates": large_oracle_moves,
                      "large_one_sided_value_queries": large_queries},
                     indent=2))


if __name__ == "__main__":
    main()
