#!/usr/bin/env python3
"""Exact prototype for blockwise apex-forest compression.

The default branch uses the constant catalogue for at most two nonforest
chords per block. Larger apex blocks accept an explicit linear-sign backend;
the project's uniform reference backend is `ft_compression.ft_backend`.

Backend contract for w = (1, positive chord magnitudes): return positive integer
z with sign(b.w) = sign(b.z) for every b in {-1,0,1}^len(w).  Frank--Tardos at
integer l1 radius len(w) supplies a stronger uniform contract in polynomial
time. The small exhaustive backend below is retained only for auditing.

No logarithms, floating point, approximate zero tests, or scipy are used.
"""

from __future__ import annotations

from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import json
import random
from typing import Callable

Matrix = list[list[Q]]
Backend = Callable[[tuple[Q, ...]], tuple[int, ...]]


def sign(x):
    return (x > 0) - (x < 0)


def determinant(a: Matrix) -> Q:
    n = len(a)
    if not n:
        return Q(1)
    b = [list(map(Q, row)) for row in a]
    ans = Q(1)
    for j in range(n):
        p = next((i for i in range(j, n) if b[i][j]), None)
        if p is None:
            return Q(0)
        if p != j:
            b[p], b[j] = b[j], b[p]
            ans = -ans
        pivot = b[j][j]
        ans *= pivot
        for i in range(j + 1, n):
            ratio = b[i][j] / pivot
            for k in range(j + 1, n):
                b[i][k] -= ratio * b[j][k]
    return ans


def minor(a: Matrix, rows, cols) -> Q:
    return determinant([[a[i][j] for j in cols] for i in rows])


def square_indices(r, c):
    for size in range(min(r, c) + 1):
        for rows in combinations(range(r), size):
            for cols in combinations(range(c), size):
                yield rows, cols


class DSU:
    def __init__(self, n):
        self.p = list(range(n))

    def find(self, x):
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def join(self, x, y):
        x, y = self.find(x), self.find(y)
        if x == y:
            return False
        self.p[x] = y
        return True


def support_edges(a):
    r = len(a)
    return [(i, r + j) for i, row in enumerate(a) for j, x in enumerate(row) if x]


def apex_vertices(a):
    r, c = len(a), len(a[0])
    edges = support_edges(a)
    result = []
    for v in range(r + c):
        dsu = DSU(r + c)
        if all(dsu.join(u, w) for u, w in edges if v not in (u, w)):
            result.append(v)
    return result


def normalise_apex(a, apex=None):
    r, c = len(a), len(a[0])
    edges = support_edges(a)
    choices = apex_vertices(a)
    if apex is None:
        if not choices:
            raise ValueError("Deleting no single row/column vertex leaves a forest")
        apex = choices[0]
    if apex not in choices:
        raise ValueError("Supplied apex does not pass the forest guard")
    dsu, tree, chords = DSU(r + c), [], []
    for edge in edges:
        if apex not in edge:
            assert dsu.join(*edge)
            tree.append(edge)
    for edge in edges:
        if apex in edge:
            (tree if dsu.join(*edge) else chords).append(edge)
    adjacency = [[] for _ in range(r + c)]
    for u, v in tree:
        adjacency[u].append(v)
        adjacency[v].append(u)
    scales = [None] * (r + c)
    for root in range(r + c):
        if scales[root] is not None:
            continue
        scales[root] = Q(1)
        stack = [root]
        while stack:
            u = stack.pop()
            for v in adjacency[u]:
                if scales[v] is None:
                    i, jj = (u, v) if u < r else (v, u)
                    scales[v] = 1 / (abs(a[i][jj - r]) * scales[u])
                    stack.append(v)
    b = [[scales[i] * a[i][j] * scales[r + j] for j in range(c)] for i in range(r)]
    assert all(abs(b[u][v - r]) == 1 for u, v in tree)
    assert all(apex in edge for edge in chords)
    return b, [(u, v - r) for u, v in chords], apex


def signed_form_table(w):
    return [(b, sign(sum((Q(t) * x for t, x in zip(b, w)), Q(0))))
            for b in product((-1, 0, 1), repeat=len(w))]


def catalogue_backend(w: tuple[Q, ...]) -> tuple[int, ...]:
    """Complete 6^d catalogue for d <= 3, proved using a 3-variable vertex."""
    if len(w) > 3:
        raise NotImplementedError("This constant catalogue covers at most two chords")
    targets = signed_form_table(w)
    for z in product(range(1, 7), repeat=len(w)):
        if all(sign(sum(t * x for t, x in zip(b, z))) == s for b, s in targets):
            return z
    raise AssertionError("The proved finite representative catalogue was exhausted")


def audit_only_backend(w: tuple[Q, ...]) -> tuple[int, ...]:
    """Exponential finite search used ONLY on selected <= 4-coordinate audits."""
    if len(w) > 4:
        raise ValueError("Audit backend dimension cap")
    targets = signed_form_table(w)
    for z in product(range(1, 9), repeat=len(w)):
        if all(sign(sum(t * x for t, x in zip(b, z))) == s for b, s in targets):
            return z
    raise ValueError("Chosen finite audit box has no representative; use a uniform FT backend")


def compress_local(a, backend: Backend | None = None, apex=None):
    b, chords, apex = normalise_apex(a, apex)
    w = (Q(1), *(abs(b[i][j]) for i, j in chords))
    if backend is None:
        backend = catalogue_backend
    z = backend(w)
    if len(z) != len(w) or any(not isinstance(x, int) or x <= 0 for x in z):
        raise ValueError("Linear-sign backend must return positive integer coordinates")
    short = [row[:] for row in b]
    for t, (i, j) in enumerate(chords, 1):
        short[i][j] = sign(b[i][j]) * Q(z[t], z[0])
    return short, {"apex": apex, "chords": chords, "weights": w, "representative": z,
                   "normalised": b, "backend": backend.__name__}


def biconnected_edge_blocks(a):
    r, c = len(a), len(a[0])
    adjacency = [[] for _ in range(r + c)]
    for u, v in support_edges(a):
        adjacency[u].append(v)
        adjacency[v].append(u)
    discovery, low = [-1] * (r + c), [0] * (r + c)
    edge_stack, blocks, clock = [], [], [0]

    def visit(u, parent):
        discovery[u] = low[u] = clock[0]
        clock[0] += 1
        for v in adjacency[u]:
            edge = (u, v) if u < v else (v, u)
            if discovery[v] < 0:
                edge_stack.append(edge)
                visit(v, u)
                low[u] = min(low[u], low[v])
                if low[v] >= discovery[u]:
                    block = []
                    while True:
                        e = edge_stack.pop()
                        block.append(e)
                        if e == edge:
                            break
                    blocks.append(sorted(block))
            elif v != parent and discovery[v] < discovery[u]:
                edge_stack.append(edge)
                low[u] = min(low[u], discovery[v])

    for root in range(r + c):
        if discovery[root] < 0:
            visit(root, -1)
    return blocks


def compress_blocks(a, backend: Backend | None = None):
    r, c = len(a), len(a[0])
    short = [[Q(0) for _ in range(c)] for _ in range(r)]
    records = []
    for edges in biconnected_edge_blocks(a):
        rows = sorted({u for u, _ in edges})
        cols = sorted({v - r for _, v in edges})
        edge_set = set(edges)
        block = [[a[i][j] if (i, r + j) in edge_set else Q(0) for j in cols] for i in rows]
        compressed, record = compress_local(block, backend)
        for ii, i in enumerate(rows):
            for jj, j in enumerate(cols):
                if (i, r + j) in edge_set:
                    short[i][j] = compressed[ii][jj]
        records.append({"rows": rows, "cols": cols, **record})
    return short, records


def audit_all_minors(a, b):
    count = zeros = 0
    for rows, cols in square_indices(len(a), len(a[0])):
        da, db = minor(a, rows, cols), minor(b, rows, cols)
        assert sign(da) == sign(db), (rows, cols, da, db, a, b)
        count += 1
        zeros += (da == 0)
    return count, zeros


def audit_affine_minors(normalised, chords):
    base = [row[:] for row in normalised]
    signed_values = [base[i][j] for i, j in chords]
    for i, j in chords:
        base[i][j] = Q(0)
    count = 0
    for rows, cols in square_indices(len(base), len(base[0])):
        const = minor(base, rows, cols)
        assert const in (-1, 0, 1)
        total = const
        for (i, j), weight in zip(chords, signed_values):
            unit = [row[:] for row in base]
            unit[i][j] = Q(1)
            coefficient = minor(unit, rows, cols) - const
            assert coefficient in (-1, 0, 1)
            total += coefficient * weight
        assert total == minor(normalised, rows, cols)
        count += 1
    return count


def recover_basis(a, b, basis):
    square = [[row[j] for j in basis] for row in a]
    den = determinant(square)
    if not den:
        return None
    x = [Q(0)] * len(a[0])
    for position, column in enumerate(basis):
        replaced = [row[:] for row in square]
        for i in range(len(a)):
            replaced[i][position] = b[i]
        x[column] = determinant(replaced) / den
    assert all(sum((v * z for v, z in zip(row, x)), Q(0)) == rhs
               for row, rhs in zip(a, b))
    return x


def theta(lengths, x=Q(2), y=Q(3)):
    """Three internally disjoint paths; distinguished chords at the first row."""
    assert len(lengths) == 3 and all(l >= 1 for l in lengths)
    assert len({l % 2 for l in lengths}) == 1
    assert sum(l == 1 for l in lengths) <= 1
    s, t = ("r", 0), (("c", 0) if lengths[0] % 2 else ("r", 1))
    next_index = {"r": 1 if t[0] == "c" else 2, "c": 1 if t[0] == "c" else 0}
    edges = []
    for p, length in enumerate(lengths):
        u = s
        for step in range(1, length + 1):
            if step == length:
                v = t
            else:
                color = "c" if u[0] == "r" else "r"
                v = (color, next_index[color])
                next_index[color] += 1
            row, col = (u[1], v[1]) if u[0] == "r" else (v[1], u[1])
            weight = (Q(1), Q(x), Q(y))[p] if step == 1 else Q(1)
            edges.append((row, col, weight))
            u = v
    a = [[Q(0) for _ in range(next_index["c"])] for _ in range(next_index["r"])]
    for i, j, weight in edges:
        a[i][j] = weight
    return a


def run_audits():
    try:
        from .ft_compression import ft_backend
    except ImportError:
        from ft_compression import ft_backend
    rng = random.Random(3801)
    report = {"matrices": 0, "minor_sign_checks": 0, "zero_minors": 0,
              "affine_minor_checks": 0, "glued_block_cases": 0,
              "large_apex_uniform_FT_cases": 0,
              "uniform_FT_backend_implemented": True}

    def check(a, backend=None, affine=False, glued=False):
        b, records = compress_blocks(a, backend)
        count, zeros = audit_all_minors(a, b)
        report["matrices"] += 1
        report["minor_sign_checks"] += count
        report["zero_minors"] += zeros
        report["glued_block_cases"] += glued
        if affine:
            for rec in records:
                report["affine_minor_checks"] += audit_affine_minors(rec["normalised"], rec["chords"])
        return b, records

    eps = Q(1, 2**160)
    weights = [(Q(1, 2), Q(1, 2)), (Q(1, 2), Q(1, 2) + eps),
               (Q(1, 2), Q(1, 2) - eps), (Q(2**150), Q(2**150 + 1)),
               (Q(1), Q(1)), (Q(2), Q(3))]
    for lengths in ((1, 3, 3), (3, 3, 3), (1, 5, 5), (2, 2, 4), (2, 4, 4)):
        for x, y in weights:
            a = theta(lengths, x, y)
            check(a, affine=True)
            row_scales = [Q(2**rng.randint(30, 80) + 1, rng.randint(1, 7)) for _ in a]
            col_scales = [Q(rng.randint(1, 7), 2**rng.randint(30, 80) + 1) for _ in a[0]]
            scaled = [[row_scales[i] * a[i][j] * col_scales[j]
                       for j in range(len(a[0]))] for i in range(len(a))]
            check(scaled)

    base = theta((1, 3, 3), Q(1, 2), Q(1, 2) + eps)
    edges = [(i, j) for i, row in enumerate(base) for j, x in enumerate(row) if x]
    for signs in product((-1, 1), repeat=len(edges)):
        a = [row[:] for row in base]
        for (i, j), s in zip(edges, signs):
            a[i][j] *= s
        check(a)

    for k in (Q(3), Q(2**170)):
        a = [[Q(1), k, k + 1, 2 * k + 1],
             [Q(1), Q(1), Q(0), Q(0)],
             [Q(1), Q(0), Q(1), Q(0)],
             [Q(1), Q(0), Q(0), Q(1)]]
        check(a, ft_backend, affine=True)
        report["large_apex_uniform_FT_cases"] += 1

    for x, y in weights:
        first, second = theta((1, 3, 3), x, y), theta((1, 3, 3), y, x)
        a = [[Q(0) for _ in range(6)] for _ in range(5)]
        for i in range(3):
            for j in range(3):
                a[i][j] = first[i][j]
                a[(3, 1, 4)[i]][j + 3] = second[i][j]
        check(a, affine=True, glued=True)

    # A genuine standard-form LP. The short solution's numerical coordinates
    # differ; the selected basis is returned to the original coefficients.
    big = Q(2**170)
    augmented = [[Q(1), big, big + Q(1, 2)],
                 [Q(1), Q(0), Q(1)],
                 [Q(1), Q(1), Q(0)]]
    short, _ = check(augmented)
    original_x = recover_basis([row[:2] for row in augmented[:2]],
                               [row[2] for row in augmented[:2]], (0, 1))
    short_x = recover_basis([row[:2] for row in short[:2]],
                            [row[2] for row in short[:2]], (0, 1))
    assert all(t >= 0 for t in original_x + short_x)
    assert original_x != short_x
    report["actual_lp_basis_recovery"] = {
        "basis": [0, 1], "original_solution": list(map(str, original_x)),
        "short_solution": list(map(str, short_x)),
        "original_primal_equalities_verified": True,
        "unique_feasible_point_hence_optimal": True,
    }

    report["scope"] = ("Exact all-minor and affine-cofactor audits; theta catalogue and uniform "
                       "Frank--Tardos reference backend both executed; LLL is not Lean-formalized.")
    output = Path(__file__).with_name("cycle_compression_checks.json")
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    run_audits()
