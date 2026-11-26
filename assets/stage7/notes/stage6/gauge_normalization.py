"""Exact preprocessing prototype for a supplied standard row basis [I | X].

Only standard-library Fraction arithmetic is used. This is neither an LP solver
nor a runtime/formal proof. Running this file performs small exact checks and
writes gauge_normalization_checks.json next to it.
"""

from collections import deque
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path


def normalize(X):
    X = [[F(x) for x in row] for row in X]
    r, c = len(X), len(X[0]) if X else 0
    if any(len(row) != c for row in X):
        raise ValueError("X must be rectangular")
    edges = [(i, j) for i in range(r) for j in range(c) if X[i][j]]
    adj = [[] for _ in range(r + c)]
    for i, j in edges:
        adj[i].append((r + j, i, j))
        adj[r + j].append((i, i, j))
    values, tree, components = [None] * (r + c), [], []
    for root in range(r + c):
        if values[root] is not None:
            continue
        values[root] = F(1)
        todo, component = deque([root]), []
        while todo:
            u = todo.popleft()
            component.append(u)
            for v, i, j in adj[u]:
                if values[v] is None:
                    values[v] = 1 / (values[u] * abs(X[i][j]))
                    tree.append((i, j))
                    todo.append(v)
        components.append(component)
    alpha, beta = values[:r], values[r:]
    Y = [[alpha[i] * X[i][j] * beta[j] for j in range(c)]
         for i in range(r)]
    tree_set = set(tree)
    D = [1 / a for a in alpha] + beta
    return {
        "alpha": alpha, "beta": beta, "normalized_X": Y,
        "tree": tree, "chords": [e for e in edges if e not in tree_set],
        "components": components, "coordinate_scale_D": D,
        "positive_map_back": [1 / d for d in D],
        "dual_map_back": D,
    }


def determinant(A):
    """Exact elimination used only by the finite checks below."""
    A, result = [row[:] for row in A], F(1)
    for j in range(len(A)):
        pivot = next((i for i in range(j, len(A)) if A[i][j]), None)
        if pivot is None:
            return F(0)
        if pivot != j:
            A[j], A[pivot] = A[pivot], A[j]
            result = -result
        p = A[j][j]
        result *= p
        for i in range(j + 1, len(A)):
            q = A[i][j] / p
            for t in range(j, len(A)):
                A[i][t] -= q * A[j][t]
    return result


def standard_bases(X):
    r, c = len(X), len(X[0]) if X else 0
    primal = [[F(i == j) for j in range(r)] + X[i] for i in range(r)]
    dual = [[-X[i][j] for i in range(r)] + [F(j == k) for k in range(c)]
            for j in range(c)]
    return primal, dual


def all_minors_unit(A):
    r, c = len(A), len(A[0]) if A else 0
    count = 0
    for k in range(min(r, c) + 1):
        for rows in combinations(range(r), k):
            for cols in combinations(range(c), k):
                value = determinant([[A[i][j] for j in cols] for i in rows])
                assert value in (-1, 0, 1), (rows, cols, value)
                count += 1
    return count


def encode(value):
    if isinstance(value, F):
        return str(value)
    if isinstance(value, dict):
        return {key: encode(item) for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [encode(item) for item in value]
    return value


def run_checks():
    cases = [
        ("signed_tree", [[2, -3, 0], [0, 5, 7]]),
        ("isolated_vertices", [[2, 0, 0], [0, -5, 0], [0, 0, 0]]),
        ("one_cycle", [[2, 3], [5, 7]]),
        ("signed_cycle_with_leaf", [[2, -3, 0], [5, 7, 11]]),
    ]
    records = []
    for name, raw in cases:
        X = [[F(x) for x in row] for row in raw]
        data = normalize(X)
        Y, r, c = data["normalized_X"], len(X), len(X[0])
        assert all(a > 0 for a in data["alpha"] + data["beta"])
        assert all(abs(Y[i][j]) == 1 for i, j in data["tree"])
        assert all((X[i][j] == 0) == (Y[i][j] == 0)
                   and X[i][j] * Y[i][j] >= 0 for i in range(r) for j in range(c))
        rho = [F(i + 2, i + 3) for i in range(r)]
        sigma = [F(2 * j + 3, j + 1) for j in range(c)]
        other = normalize([[rho[i] * X[i][j] * sigma[j] for j in range(c)]
                           for i in range(r)])
        assert other["tree"] == data["tree"]
        assert other["normalized_X"] == Y
        assert all(d * b == 1 for d, b in
                   zip(data["coordinate_scale_D"], data["positive_map_back"]))
        counts = None
        if not data["chords"]:
            counts = [all_minors_unit(B) for B in standard_bases(Y)]
        records.append({"case": name, "input_X": X, "output": data,
                        "positive_scaling_invariance": True,
                        "tree_edges_abs_one": True,
                        "forest_primal_dual_minor_counts": counts})

    cancellation = []
    epsilon = F(1, 2**80)
    for offset in (-epsilon, F(0), epsilon):
        gamma = 1 + offset
        data = normalize([[F(1), F(1)], [F(1), gamma]])
        assert len(data["chords"]) == 1
        det = determinant(data["normalized_X"])
        assert det == gamma - 1 == offset
        cancellation.append({"gamma": gamma, "minor": det,
                             "expected_gamma_minus_one": offset})
    return {"status": "all_exact_checks_passed", "arithmetic": "fractions.Fraction",
            "scope": "Finite examples of preprocessing only; no LP or runtime proof.",
            "cases": records, "one_cycle_cancellation": cancellation}


if __name__ == "__main__":
    result = run_checks()
    output = Path(__file__).with_name("gauge_normalization_checks.json")
    output.write_text(json.dumps(encode(result), ensure_ascii=False, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "cases": len(result["cases"]),
                      "cancellation_cases": len(result["one_cycle_cancellation"]),
                      "output": str(output)}, ensure_ascii=False))
