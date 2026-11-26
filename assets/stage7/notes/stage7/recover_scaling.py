"""Exact Fraction prototype of the Stage 7 local scaling reconstruction.

Input rows are exact, already oriented cofactor rows, each on one side.
This is not the source calibration algorithm or a complete LP solver.
Run: python notes/stage7/recover_scaling.py
"""

from fractions import Fraction as F


def sign(x):
    return (x > 0) - (x < 0)


def exact_rows(rows, pivots, sides, d):
    answer = []
    for q, t, h in zip(rows, pivots, sides):
        assert h in (1, -1) and q[t] != 0
        denom = abs(q[t]) * d[t] ** h
        answer.append([q[i] * d[i] ** h / denom for i in range(len(d))])
    return answer


def recover_scaling(rows, pivots, sides, short_basis, eta):
    """Recover positive d from B +/- 2 eta via synchronous min-times paths.

    Feasibility is promised by the caller's calibration theorem.  The final
    exact check raises ValueError if the promise or input data are violated.
    Edge convention: (u, v, w) encodes d[v] <= w * d[u].
    """
    assert eta > 0
    n = len(rows[0])
    assert n >= 1
    edges = []
    for q, t, h, brow in zip(rows, pivots, sides, short_basis):
        assert len(q) == len(brow) == n and h in (1, -1)
        assert q[t] != 0
        for i in range(n):
            if q[i] == 0:
                assert brow[i] == 0, "Calibration must preserve exact zeros."
                continue
            a = abs(q[i]) / abs(q[t])
            b = sign(q[i]) * brow[i]
            lower, upper = max(F(0), b - 2 * eta), b + 2 * eta
            if upper <= 0:
                raise ValueError("No strictly positive interval upper bound.")
            if h == 1:
                edges.append((t, i, upper / a))
                if lower > 0:
                    edges.append((i, t, a / lower))
            else:
                edges.append((i, t, upper / a))
                if lower > 0:
                    edges.append((t, i, a / lower))
    d = [F(1) for _ in range(n)]
    for _ in range(n - 1):
        previous, d = d, d.copy()
        for u, v, w in edges:
            d[v] = min(d[v], w * previous[u])
    if not all(x > 0 for x in d):
        raise ValueError("Nonpositive potential.")
    if not all(d[v] <= w * d[u] for u, v, w in edges):
        raise ValueError("Infeasible multiplicative constraints.")
    exact_basis = exact_rows(rows, pivots, sides, d)
    assert all(abs(x - b) <= 2 * eta
               for xrow, brow in zip(exact_basis, short_basis)
               for x, b in zip(xrow, brow))
    for q, t, xrow in zip(rows, pivots, exact_basis):
        assert xrow[t] == sign(q[t]), "Pivot orientation must be retained."
    return d, exact_basis, edges


def check_reciprocal_orthogonality(basis, sides):
    for j, h in enumerate(sides):
        for k, g in enumerate(sides):
            if h != g:
                assert sum(x * y for x, y in zip(basis[j], basis[k])) == 0


def run_checks():
    # A long original coefficient yields a long explicit scale.  The number
    # of min-times rounds is still n-1, independent of its bit length.
    eta = F(1, 64)
    huge = F(2 ** 80)
    rows = [[F(1), huge], [huge, F(-1)]]
    pivots, sides = [0, 1], [1, -1]
    short = [[F(1), F(0)], [F(0), F(-1)]]
    hidden = exact_rows(rows, pivots, sides, [F(1), 1 / huge ** 2])
    assert max(abs(x - b) for row, br in zip(hidden, short)
               for x, b in zip(row, br)) <= eta
    d, basis, edges = recover_scaling(rows, pivots, sides, short, eta)
    assert d == [F(1), 2 * eta / huge]
    check_reciprocal_orthogonality(basis, sides)

    # The same B allows scales that destroy visibility of a formerly tied
    # positive circuit coordinate: compatibility is not common demand.
    a = F(1, 4096)
    rows = [[F(1), F(0), a], [F(0), F(1), -a], [-a, a, F(1)]]
    pivots, sides = [0, 1, 2], [1, 1, -1]
    short = [[F(1), F(0), F(0)], [F(0), F(1), F(0)],
             [F(0), F(0), F(1)]]
    d, basis, edges = recover_scaling(rows, pivots, sides, short, eta)
    check_reciprocal_orthogonality(basis, sides)
    for K in [F(1), F(4), F(2 ** 100)]:
        alternative = exact_rows(rows, pivots, sides, [F(1), K, F(1)])
        assert max(abs(x - b) for row, br in zip(alternative, short)
                   for x, b in zip(row, br)) <= a
        check_reciprocal_orthogonality(alternative, sides)
        if K > 3:
            assert F(1) < K / 3

    # The chosen min-times algorithm itself need not preserve an old tie.
    b = eta / 2
    a = b / 8
    rows = [[F(1), F(0), a], [F(0), F(1), -b], [-a, b, F(1)]]
    old_d = [a / b, F(1), F(1)]
    old_basis = exact_rows(rows, pivots, sides, old_d)
    assert max(abs(x - z) for row, br in zip(old_basis, short)
               for x, z in zip(row, br)) <= eta
    d, basis, edges = recover_scaling(rows, pivots, sides, short, eta)
    assert d == [F(1), F(1), F(1)]
    circuit = [b, a, F(0)]
    assert circuit[0] * old_d[0] == circuit[1] * old_d[1]
    assert circuit[1] * d[1] < max(x * s for x, s in zip(circuit, d)) / 3
    check_reciprocal_orthogonality(basis, sides)

    # Nonzero lower endpoints and both edge directions.
    a = F(37, 100)
    rows = [[F(1), F(0), a], [F(0), F(1), -a], [-a, a, F(1)]]
    hidden = exact_rows(rows, pivots, sides, [F(3), F(7), F(2)])
    eta = F(1, 4096)
    short = [[F(round(x / eta)) * eta for x in row] for row in hidden]
    assert max(abs(x - b) for row, br in zip(hidden, short)
               for x, b in zip(row, br)) <= eta
    d, basis, edges = recover_scaling(rows, pivots, sides, short, eta)
    check_reciprocal_orthogonality(basis, sides)
    print("4 exact Fraction checks passed: scaling recovery, pivot signs,")
    print("reciprocal orthogonality, interval error, and demand-visibility counterexample.")


if __name__ == "__main__":
    run_checks()
