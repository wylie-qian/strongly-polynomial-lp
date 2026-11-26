"""Exact certificate transfers, targeted charts and circuit exchange distances."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage15.check_cactus import basis_tableau, determinant, independent_rows, sign


def select(rows, cols):
    return [[row[i] for i in cols] for row in rows]


def dual_chart(table, basis, n):
    """Canonical row basis of the orthogonal complement, with its identity columns."""
    rest = [i for i in range(n) if i not in basis]
    dual = []
    for j in rest:
        row = [F(0)] * n
        row[j] = 1
        for i, primal in zip(basis, table):
            row[i] = -primal[j]
        dual.append(row)
    return dual, rest


def cocircuit(rows, zero_basis, n):
    return tuple(determinant(select(rows, (*zero_basis, j))) for j in range(n))


def nonnegative(row, target=None):
    if (target is not None and not row[target]) or not any(row):
        return None
    first = next(x for x in row if x)
    normalized = tuple(x / first for x in row)
    return normalized if all(x >= 0 for x in normalized) else None


def short_proposal(rows, target, n):
    """Small-test implementation of the short LP followed by elementary support recovery."""
    if rows:
        for zero_basis in combinations(range(n), len(rows) - 1):
            row = cocircuit(rows, zero_basis, n)
            if nonnegative(row, target):
                return zero_basis, row
    return None


def verify_proposal(original, proposal, target):
    zeros, short = proposal
    exact = cocircuit(original, zeros, len(short))
    witness = nonnegative(exact, target)
    if witness:
        return witness, None
    j = next(j for j, (x, y) in enumerate(zip(short, exact)) if sign(x) != sign(y))
    return None, (*zeros, j)


def fundamental_witnesses(matrix, basis, n):
    table = basis_tableau(matrix, basis)
    if table is None:
        return []
    dual, _ = dual_chart(table, basis, n)
    out = []
    for h, rows in ((1, table), (-1, dual)):
        for row in rows:
            if all(x >= 0 for x in row):
                out.append((h, frozenset(i for i, x in enumerate(row) if x)))
    return out


def exchange_tableau(chart, home, removed, inserted):
    """Update directly from one fixed chart, replacing the indicated pivot slots."""
    if not removed:
        return chart
    slots = [home.index(i) for i in removed]
    s = len(slots)
    block = [[chart[i][j] for j in inserted] + chart[i] for i in slots]
    solved = basis_tableau(block, range(s))
    if solved is None:
        return None
    pivot_rows = [row[s:] for row in solved]
    result = []
    for i, row in enumerate(chart):
        if i in slots:
            result.append(pivot_rows[slots.index(i)])
        else:
            result.append([x - sum(row[j]*p[k] for j, p in zip(inserted, pivot_rows))
                           for k, x in enumerate(row)])
    return result


def priority_basis(matrix, tiers, tie_order):
    """Run the row-by-row cofactor search with strict priority between price tiers."""
    active = []
    visited = []
    for k in range(1, len(matrix) + 1):
        row = cocircuit(matrix[:k], active, len(tiers))
        visited.append(row)
        active.append(min((i for i, x in enumerate(row) if x),
                          key=lambda i: (tiers[i], tie_order[(i+k) % len(tiers)])))
    return active, visited


def restricted_supports(table, basis, subset):
    """Enumerate a restricted chart's nonnegative rays by dimension and codimension."""
    local = [row for pivot, row in zip(basis, table) if pivot in subset]
    assert all(not x or i in subset for row in local for i, x in enumerate(row))
    cols = sorted(subset)
    n = len(cols)
    g = select(local, cols)
    pivots = [cols.index(i) for i in basis if i in subset]
    equations, _ = dual_chart(g, pivots, n)
    from_zeros, from_support = set(), set()
    if g:
        for z in combinations(range(n), len(g)-1):
            ray = nonnegative(cocircuit(g, z, n))
            if ray:
                from_zeros.add(frozenset(cols[i] for i, x in enumerate(ray) if x))
    for size in range(1, min(n, len(equations)+1)+1):
        for sel in combinations(range(n), size):
            block = select(equations, sel)
            rows = [block[i] for i in independent_rows(block)]
            if len(rows) != size-1:
                continue
            vec = [(-1)**j * determinant(select(rows, [i for i in range(size) if i != j]))
                   for j in range(size)]
            if all(vec) and nonnegative(vec):
                from_support.add(frozenset(cols[i] for i in sel))
    assert from_zeros == from_support
    return from_zeros


def check_small_matrices():
    rng = Random(17011)
    region_rng = Random(17012)
    counts = Counter()
    for r, d, repetitions in ((1, 3, 27), (2, 2, 81), (3, 3, 25)):
        n = r + d
        domain = product((-1, 0, 1), repeat=r*d) if r <= 2 else (
            [rng.randrange(-2, 3) for _ in range(r*d)] for _ in range(repetitions))
        for raw in domain:
            base = list(range(r))
            a = [[F(i == j) for j in base] + [F(x) for x in raw[d*i:d*(i+1)]]
                 for i in base]
            dual, complement = dual_chart(a, base, n)
            groups = {}
            for h, rows in ((1, a), (-1, dual)):
                for z in combinations(range(n), len(rows)-1):
                    g = nonnegative(cocircuit(rows, z, n))
                    if g:
                        s = frozenset(i for i, x in enumerate(g) if x)
                        groups[(h, s)] = n
            for b in combinations(range(n), r):
                removed = [i for i in base if i not in b]
                inserted = [j for j in b if j not in base]
                order_b = base.copy()
                for i, j in zip(removed, inserted):
                    order_b[base.index(i)] = j
                assert exchange_tableau(a, base, removed, inserted) == basis_tableau(a, order_b)
                counts["direct small-block updates"] += 1
                for key in fundamental_witnesses(a, b, n):
                    groups[key] = min(groups[key], len(set(base) - set(b)))
            for (h, s), distance in groups.items():
                assert distance == len(s.intersection(base if h > 0 else complement)) - 1
                counts["exchange distances"] += 1
            # A label-based preference yields exact restricted subspace bases.
            negative = {i for i in range(n) if region_rng.randrange(2)}
            positive = set(range(n)) - negative
            pref, _ = priority_basis(a, [int(i not in negative) for i in range(n)], list(range(n)))
            exact = basis_tableau(a, pref)
            perp, rev = dual_chart(exact, pref, n)
            for side, table, pivots, region in ((1, exact, pref, positive), (-1, perp, rev, negative)):
                found = restricted_supports(table, pivots, region)
                expected = {s for (h, s) in groups if h == side and s <= region}
                assert found == expected
                counts["restricted chart comparisons"] += 1
            # Drop some nonzero entries, as permitted in a finite short chart.
            approx = [[val if j < r or rng.randrange(2) else F(0)
                       for j, val in enumerate(row)] for row in a]
            approx_dual, _ = dual_chart(approx, base, n)
            for t in range(n):
                proposals = [(true, short_proposal(sr, t, n))
                             for true, sr in ((a, approx), (dual, approx_dual))]
                assert sum(pr is not None for _, pr in proposals) == 1
                for true, proposal in proposals:
                    if proposal is None:
                        continue
                    witness, bad = verify_proposal(true, proposal, t)
                    if bad is None:
                        assert witness[t] > 0 and all(x >= 0 for x in witness)
                        counts["certified candidates"] += 1
                    else:
                        short = approx if true is a else approx_dual
                        assert sign(determinant(select(short, bad))) != sign(determinant(select(true, bad)))
                        counts["reported minor discrepancies"] += 1
            order = list(range(n))
            rng.shuffle(order)
            tiers = [rng.randrange(3) for _ in range(n)]
            b, _ = priority_basis(a, tiers, order)
            chart = basis_tableau(a, b)
            for level in sorted(set(tiers)):
                u = [i for i in range(n) if tiers[i] <= level]
                rank = len(independent_rows(select(a, u)))
                assert rank == len(set(u).intersection(b))
                for j, row in zip(b, chart):
                    if j not in u:
                        assert all(row[i] == 0 for i in u)
                counts["flag ranks"] += 1
            full, _ = priority_basis(a, order, order)
            rev, _ = priority_basis(dual, [-x for x in order], order)
            assert set(full).isdisjoint(rev) and len(full) + len(rev) == n
            for chosen, matrix, ranks in ((full, a, order), (rev, dual, [-x for x in order])):
                table = basis_tableau(matrix, chosen)
                for i, row in zip(chosen, table):
                    assert all(i == j or not x or ranks[i] < ranks[j] for j, x in enumerate(row))
            counts["complementary extreme charts"] += 1
    return dict(counts)


def collision():
    n = 4
    e = 10_000*n*n + 6
    # Literal manuscript cutoffs; ceil(log2(z)) for a positive integer z.
    k = (n+1)*e + ((n+1)*(e+5)**(n+1)-1).bit_length()
    eta_bits = k + (4*(2*n+1)**6-1).bit_length()
    eta = F(1, 1 << eta_bits)
    d, s = eta/64, F(1, 2)

    def initial_proxy(x):
        if not x:
            return None
        if abs(x) == 1:
            return 0
        # The true logarithm is within eta/8 of -1 before the series error.
        assert abs(abs(x)-s) <= d
        return -1

    histories = []
    stable_histories = []
    for perturbation in (d, -d):
        a = [[1, 0, s, -s], [0, 1, -s, s+perturbation]]
        dual, _ = dual_chart(a, (0, 1), n)
        trace = []
        for rows in (a, dual):
            pivots = []
            for j in range(1, len(rows)+1):
                cf = cocircuit(rows[:j], pivots, n)
                grid = [initial_proxy(x) for x in cf]
                pivot = max((i for i, v in enumerate(grid) if v is not None), key=grid.__getitem__)
                pivots.append(pivot)
                trace.append((tuple(map(sign, cf)), tuple(grid), pivot))
        histories.append(trace)
        # Check the joint stage-16 terminal scan, including cross-block zeros.
        joined = [row + [0]*n for row in a] + [[0]*n + row for row in dual]
        basis = [0, 1, n+2, n+3]
        scan = []
        for pivot in basis:
            cf = cocircuit(joined, [i for i in basis if i != pivot], 2*n)
            grid = [initial_proxy(x) for x in cf]
            assert grid[pivot] == max(v for v in grid if v is not None)
            scan.append((tuple(map(sign, cf)), tuple(grid)))
        stable_histories.append(scan)
        if perturbation > 0:
            x = (2*s+d)/(2*s)
            assert all(v > 0 for v in (x, 1, s*x-s, -s*x+s+d))
        else:
            z, w = F(1), 1+d/(2*s)
            neg = [z*dual[0][i]+w*dual[1][i] for i in range(n)]
            assert all(v > 0 for v in neg)
            assert all(sum(x*y for x, y in zip(row, neg)) == 0 for row in a)
        # At the second price the first positive row prefers 3 and 4.
        p = (4, 4, 0, 0)
        first = max((i for i, v in enumerate(a[0]) if v),
                    key=lambda i: (0 if abs(a[0][i]) == 1 else -1)-p[i])
        other = 5-first
        assert {first, other} == {2, 3}
        cf = cocircuit(a, [first], n)
        assert cf[other] * (1 if first == 2 else -1) == s * perturbation
    assert histories[0] == histories[1]
    assert stable_histories[0] == stable_histories[1]
    assert [t[2] for t in histories[0]] == [0, 1, 2, 3]
    return eta_bits


def cycle_barrier(r):
    scale = F(1, 2)
    rows = [[F(i == j) for j in range(r)] +
            [scale * (int(i == j) - int(i == (j+1) % r)) for j in range(r)]
            for i in range(r)]
    wanted = {(1, frozenset(range(r))), (-1, frozenset(range(r,2*r)))}
    least = {w: 2*r for w in wanted}
    for b in combinations(range(2*r), r):
        for w in fundamental_witnesses(rows, b, 2*r):
            assert w in wanted
            least[w] = min(least[w], sum(i >= r for i in b))
    assert set(least.values()) == {r-1}
    tiers = [1]*r + [0]*r
    directed, _ = priority_basis(rows, tiers, list(range(2*r)))
    assert len(set(directed).intersection(range(r))) == 1
    assert set(fundamental_witnesses(rows, directed, 2*r)) == wanted
    return min(least.values())


if __name__ == "__main__":
    print("Exact matrix checks:", check_small_matrices())
    print("Cold collision and next signed minor; original eta denominator bits exponent:",
          collision())
    print("Cycle basis distances (r=2..5):", [cycle_barrier(r) for r in range(2,6)])
