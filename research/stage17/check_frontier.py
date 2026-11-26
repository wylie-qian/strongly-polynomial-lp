"""Certify nonnegative supports from an exact fundamental tableau and a positive seed."""

from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "stage16"))
from check_lp import independent_rows, positive_circuits, solve_equalities


def graph_support(g, seed):
    """Return a maximum-support witness of the gain inequalities in the note.

    Column j encodes sum_i g[i][j] * x[i] >= 0. All comparisons are exact.
    """
    r, k = len(seed), len(g[0]) if g else 0
    assert r == len(g) and all(len(row) == k for row in g)
    assert all(value > 0 for value in seed)
    gain = [[F(0) for _ in range(r)] for _ in range(r)]
    zeros = set()
    for col in range(k):
        pos = [i for i in range(r) if g[i][col] > 0]
        neg = [i for i in range(r) if g[i][col] < 0]
        if not pos:
            zeros.update(neg)
        elif neg:
            scale = -sum(F(g[i][col]) * seed[i] for i in neg)
            scale /= sum(F(g[i][col]) * seed[i] for i in pos)
            for tail in neg:
                for head in pos:
                    gain[tail][head] = max(gain[tail][head], scale)

    # Synchronous steps in the reverse graph. A last-step improvement can
    # reach a gainful cycle in the original graph.
    values = [F(1)] * r
    for _ in range(r):
        new = [max([values[i], *(gain[i][j] * values[j] for j in range(r))])
               for i in range(r)]
        improved = {i for i in range(r) if new[i] > values[i]}
        values = new
        if not improved:
            break
    else:
        if r:
            zeros.update(improved)
    pending = list(zeros)
    while pending:
        head = pending.pop()
        for tail in range(r):
            if gain[tail][head] and tail not in zeros:
                zeros.add(tail)
                pending.append(tail)

    live = [i for i in range(r) if i not in zeros]
    paths = [row.copy() for row in gain]
    for i in live:
        paths[i][i] = F(1)
    for mid in live:
        for src in live:
            for dst in live:
                paths[src][dst] = max(paths[src][dst], paths[src][mid] * paths[mid][dst])
    u = [sum(paths[src][i] for src in live) if i not in zeros else F(0) for i in range(r)]
    for i in range(r):
        for j in range(r):
            assert u[j] >= gain[i][j] * u[i]
    x = [yi * ui for yi, ui in zip(seed, u)]
    slack = [sum(g[i][j] * x[i] for i in range(r)) for j in range(k)]
    assert all(s >= 0 for s in slack)
    return x + slack


def tableau_equations(g):
    r, n = len(g), len(g[0])
    return [[*(-g[i][j] for i in range(r)), *(int(s == j) for s in range(n))]
            for j in range(n)]


def support(w):
    return {i for i, x in enumerate(w) if x}


def true_support(equations, width):
    return {i for indices, _ in positive_circuits(equations, width) for i in indices}


def exact_inner_support(g, seed):
    """Test the graph routine independently by enumerating boxed circuit supports."""
    r, k = len(g), len(g[0])
    # The variables are normalized u. Keep the original output slacks explicitly.
    rows = [[-g[i][j] * seed[i] for i in range(r)]
            + [F(i == j) for i in range(k)] for j in range(k)]
    width = r + k
    for j in range(k):
        pos = [i for i in range(r) if g[i][j] > 0]
        neg = [i for i in range(r) if g[i][j] < 0]
        if not pos:
            for i in neg:
                rows.append([F(u == i) for u in range(width)])
        elif neg:
            a = sum(g[i][j] * seed[i] for i in pos)
            b = -sum(g[i][j] * seed[i] for i in neg)
            for i in pos:
                for h in neg:
                    for row in rows:
                        row.append(F(0))
                    row = [F(0)] * (width + 1)
                    row[h], row[i], row[-1] = b, -a, 1
                    rows.append(row)
                    width += 1
    return {i for i in true_support(rows, width) if i < r + k}


def thin_instance(scale):
    return [[(F(1) - F(5, 2) * (i == j)) / (4 * (scale if i == 2 else 1))
             for j in range(3)] for i in range(3)]


def rows_of_tableau(g):
    return [[F(i == j) for i in range(len(g))] for j in range(len(g))] + list(map(list, zip(*g)))


def monotone_elimination(rows, r):
    """Compile the projection for all right sides by one-sided Fourier elimination."""
    n = len(rows)
    active = list(range(r))
    current = [(list(map(F, row)), [F(i == j) for j in range(n)]) for i, row in enumerate(rows)]
    trace = []
    while active:
        for offset, _ in enumerate(active):
            pos = [j for j, (a, _) in enumerate(current) if a[offset] > 0]
            neg = [j for j, (a, _) in enumerate(current) if a[offset] < 0]
            if min(len(pos), len(neg)) <= 1:
                break
        else:
            break
        chosen = None
        if pos and neg:
            chosen = neg[0] if len(neg) == 1 else pos[0]
        trace.append((active.copy(), offset, current, chosen))
        next_rows = []
        for j, (a, witness) in enumerate(current):
            if j == chosen:
                continue
            value = a[offset]
            if value and chosen is None:
                continue
            if value:
                pivot, multiplier = current[chosen]
                factor = -value / pivot[offset]
                assert factor >= 0
                a = [v + factor * w for v, w in zip(a, pivot)]
                witness = [v + factor * w for v, w in zip(witness, multiplier)]
            next_rows.append((a[:offset] + a[offset + 1:], witness))
        active.pop(offset)
        current = next_rows
    return active, current, trace


def lift_solution(trace, b, residual=None):
    values = dict(residual or {})
    for active, offset, current, pivot in reversed(trace):
        bounds = []
        for j, (a, combination) in enumerate(current):
            if not a[offset] or (pivot is not None and j != pivot):
                continue
            rhs = sum(x * y for x, y in zip(combination, b))
            known = sum(c * values[k] for h, (c, k) in enumerate(zip(a, active)) if h != offset)
            bounds.append((a[offset], (rhs - known) / a[offset]))
        if pivot is not None:
            value = bounds[0][1]
        elif not bounds:
            value = F(0)
        elif bounds[0][0] > 0:
            value = max([F(0), *(v for _, v in bounds)])
        else:
            value = min([F(0), *(v for _, v in bounds)])
        values[active[offset]] = value
    return [values[i] for i in range(len(values))]


def complementary_signs(g):
    """Return maximal primal and dual witnesses when the compiled table is empty."""
    rows = rows_of_tableau(g)
    r, n = len(g), len(rows)
    remaining, current, trace = monotone_elimination(rows, r)
    if remaining:
        return None
    dual = [sum(q[j] for _, q in current) for j in range(n)]
    b = [F(v == 0) for v in dual]
    coefficients = lift_solution(trace, b)
    primal = [sum(c * x for c, x in zip(row, coefficients)) for row in rows]
    assert all(y >= q for y, q in zip(primal, b))
    assert all(y >= 0 for y in dual)
    assert all(sum(dual[j] * rows[j][i] for j in range(n)) == 0 for i in range(r))
    assert all((v > 0) != (w > 0) for v, w in zip(primal, dual))
    return primal, dual


def check_residual(g):
    """Cross-check the common projection and reverse substitution on small tables."""
    rows = rows_of_tableau(g)
    r, n = len(g), len(rows)
    remaining, residual, trace = monotone_elimination(rows, r)
    width = len(remaining)
    assert width
    original = true_support(tableau_equations(g), n)
    # The untouched unit lower bounds survive, so a nonempty residual
    # polyhedron is pointed and has a vertex. Enumerate its candidate bases.
    bases = []
    for subset in combinations(range(len(residual)), width):
        a = [residual[i][0] for i in subset]
        if len(independent_rows(a)) == width:
            bases.append((subset, a))
    targets = [{j} for j in range(n)] + [original, set(range(n))]
    for target in targets:
        b = [F(i in target) for i in range(n)]
        rhs = [sum(x * y for x, y in zip(lam, b)) for _, lam in residual]
        for subset, a in bases:
            point = solve_equalities(a, [rhs[i] for i in subset], width)
            if all(sum(x * y for x, y in zip(row, point)) >= h
                   for (row, _), h in zip(residual, rhs)):
                lifted = lift_solution(trace, b, dict(zip(remaining, point)))
                assert all(sum(x * y for x, y in zip(row, lifted)) >= h for row, h in zip(rows, b))
                assert target <= original
                break
        else:
            assert not target <= original
    return len(targets)


def dense_first_chart(blocks, coupling=1):
    core = ((-1, 1, 1), (1, -F(1, 16), 4), (1, F(1, 16), -16))
    n = 3 * blocks
    return [[F(core[i % 3][j % 3] if i // 3 == j // 3 else F(coupling, 1000 * blocks)) / 64
             for j in range(n)] for i in range(n)]


def check_elimination():
    rng = random.Random(1718)
    complete = mixed = residuals = rhs_checks = 0
    for r, k in [(2, 2), (3, 3), (3, 4), (4, 3)]:
        for _ in range(40):
            g = [[F(rng.randrange(4)) for _ in range(k)] for _ in range(r)]
            for j in range(min(r, k)):
                g[j][j] = -F(rng.randint(1, 5))
            for mixed_case in (False, True):
                if mixed_case:
                    g = [[F(rng.randrange(-3, 4)) for _ in range(k)] for _ in range(r)]
                result = complementary_signs(g)
                if result is None:
                    assert mixed_case
                    residuals += 1
                    rhs_checks += check_residual(g)
                    continue
                primal, _ = result
                assert support(primal) == true_support(tableau_equations(g), r + k)
                complete += 1
                mixed += mixed_case
    for blocks in (1, 2, 4, 8):
        g = dense_first_chart(blocks)
        r = len(g)
        seeds = ([F(1)] * r, [1 / max(map(abs, row)) for row in g])
        assert all(not support(graph_support(g, y)) for y in seeds)
        primal, dual = complementary_signs(g)
        assert len(support(primal)) == 2 * r and not support(dual)
        if blocks > 1:
            h = dense_first_chart(blocks, -1)
            dual_chart = [[-h[i][j] for i in range(r)] for j in range(r)]
            assert all(not support(graph_support(h, y)) for y in seeds)
            assert all(not support(graph_support(dual_chart, y)) for y in seeds)
            assert complementary_signs(h) is None and complementary_signs(dual_chart) is None
            x = [F(1), F(1), F(1, 16)] * blocks
            assert all(sum(x[i] * h[i][j] for i in range(r)) > 0 for j in range(r))
    return complete, mixed, residuals, rhs_checks


def check_hidden_scale():
    # The strict true witness has all six coordinates positive. Every seed
    # below fails on the same input; reading the exact row scales succeeds.
    seeds = [(1, 1, 1), (2, 1, 4), (1, 7, 10**19), (1, 2**100, 2**110)]
    scale = 2**150
    g = thin_instance(scale)
    actual = true_support(tableau_equations(g), 6)
    assert actual == set(range(6))
    dual = [[-g[i][j] for i in range(3)] for j in range(3)]
    for seed in seeds:
        assert not support(graph_support(g, seed))
        assert not support(graph_support(dual, seed))
    rescaled = [1 / max(map(abs, row)) for row in g]
    assert support(graph_support(g, rescaled)) == actual
    return len(seeds)


def check():
    rng = random.Random(1717)
    arbitrary = exact = inner = 0
    for r, k in [(2, 2), (2, 3), (3, 2), (3, 3), (4, 2)]:
        for _ in range(32):
            g = [[F(rng.randint(-2, 3)) for _ in range(k)] for _ in range(r)]
            seed = [F(rng.randrange(1, 5), rng.randrange(1, 5)) for _ in range(r)]
            found = support(graph_support(g, seed))
            possible = true_support(tableau_equations(g), r + k)
            assert found <= possible
            arbitrary += 1
            if all(sum(g[i][j] != 0 for i in range(r)) <= 2
                   or all(g[i][j] >= 0 for i in range(r))
                   or all(g[i][j] <= 0 for i in range(r)) for j in range(k)):
                assert found == possible
                exact += 1
            if r == k == 2 or (r == 3 and k == 2 and inner < 45):
                assert found == exact_inner_support(g, seed)
                inner += 1
    for entries in product((-1, 0, 1), repeat=4):
        g = [list(map(F, entries[:2])), list(map(F, entries[2:]))]
        assert support(graph_support(g, (1, 1))) == true_support(tableau_equations(g), 4)
        exact += 1
    print(f"{arbitrary} random dense tableaux certified, {exact} complete support comparisons")
    print(f"{inner} independently expanded inner cones; {check_hidden_scale()} failing seeds on one real chart")
    complete, mixed, residuals, rhs_checks = check_elimination()
    print(f"One-sided elimination: {complete} complementary certificates, including {mixed} unrestricted draws;"
          f" {rhs_checks} right sides checked on {residuals} residual instances."
          f" Four dense matching tables resolved and three"
          f" two-sided stalled charts verified, up to 48 coordinates.")


if __name__ == "__main__":
    check()
