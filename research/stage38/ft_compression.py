#!/usr/bin/env python3
"""Exact Frank--Tardos peeling backend, with short-input LLL.

Implements the construction in the pinned OpenAI paper's compression.tex,
lemmas peel and ft. Input rationals are used only in exact arithmetic and
comparisons. Dyadic approximation uses bounded binary search, never a floor
operation on an arbitrary original input. LLL sees only dimension/radius-sized
integers. A direct exact-rational LLL reference routine supplies the vector;
its reduction inequalities, transformation, and needed norm bound are checked.

This is a reference implementation, not a formal verification of LLL or an
end-to-end LP solver. Full Turing bit time still depends on original bit size.
"""

from __future__ import annotations

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
import random

def sign(x):
    return (x > 0) - (x < 0)


def _gram_schmidt(rows):
    d = len(rows)
    orthogonal, norms = [], []
    mu = [[Q(0) for _ in range(d)] for _ in range(d)]
    for i, row in enumerate(rows):
        v = list(map(Q, row))
        for j in range(i):
            mu[i][j] = sum((Q(x) * y for x, y in zip(row, orthogonal[j])), Q(0)) / norms[j]
            v = [x - mu[i][j] * y for x, y in zip(v, orthogonal[j])]
        norm = sum((x*x for x in v), Q(0))
        assert norm > 0
        orthogonal.append(v)
        norms.append(norm)
    return mu, norms


def _exact_lll(original):
    """Classical delta=3/4 LLL, recomputing exact GS after each row operation.

    This deliberately simple polynomial reference backend is slower than
    optimized LLL. Rounding acts only on short rational GS coefficients.
    """
    rows = [row[:] for row in original]
    d = len(rows)
    transform = [[int(i == j) for j in range(d)] for i in range(d)]
    mu, norms = _gram_schmidt(rows)
    k, iterations = 1, 0
    while k < d:
        iterations += 1
        for j in range(k - 1, -1, -1):
            value = mu[k][j] + Q(1, 2)
            nearest = value.numerator // value.denominator
            if nearest:
                rows[k] = [x - nearest*y for x, y in zip(rows[k], rows[j])]
                transform[k] = [x - nearest*y for x, y in zip(transform[k], transform[j])]
                mu, norms = _gram_schmidt(rows)
        if norms[k] >= (Q(3, 4) - mu[k][k - 1]**2) * norms[k - 1]:
            k += 1
        else:
            rows[k], rows[k - 1] = rows[k - 1], rows[k]
            transform[k], transform[k - 1] = transform[k - 1], transform[k]
            mu, norms = _gram_schmidt(rows)
            k = max(1, k - 1)
    assert all(abs(mu[i][j]) <= Q(1, 2) for i in range(d) for j in range(i))
    assert all(norms[i] >= (Q(3, 4) - mu[i][i-1]**2) * norms[i-1]
               for i in range(1, d))
    assert [[sum(transform[i][j] * original[j][k] for j in range(d))
             for k in range(len(original[0]))] for i in range(d)] == rows
    return rows, iterations


def _dyadic_lower(value: Q, scale: Q, denominator: int):
    """floor(D * value/scale) using O(log D) sign queries, |value|<=scale."""
    if not scale > 0 or abs(value) > scale:
        raise ValueError("Dyadic normalization precondition")
    low, high, queries = -denominator, denominator + 1, 0
    left = denominator * value
    while high - low > 1:
        middle = (low + high) // 2  # short integers only
        queries += 1
        if scale * middle <= left:
            low = middle
        else:
            high = middle
    assert Q(low, denominator) <= value / scale < Q(low + 1, denominator)
    return low, queries


def compress_signs(weights, radius: int, *, with_trace=False):
    """Return integer z preserving signs of b.w for all integer ||b||_1<=radius.

    No enumeration of forms occurs in the algorithm. m LLL calls suffice.
    The checks below certify every needed peeling inequality for this input;
    the uniform guarantee uses the classical LLL short-vector theorem.
    """
    if not isinstance(radius, int) or radius < 1:
        raise ValueError("radius must be a positive integer")
    w = tuple(map(Q, weights))
    m = len(w)
    if m == 0:
        return ((), {"dimension": 0, "rounds": 0}) if with_trace else ()
    C = (1 << (m * (m + 1))) * (4 * radius) ** (m + 1)
    epsilon = Q(1, 2 * radius)
    grid_bits = (8 * radius * C).bit_length()
    D = 1 << grid_bits
    S = D * C
    base = 2 * C * radius + 1
    remainder = list(w)
    digits, scales, rounds = [], [], []
    dyadic_queries = 0
    while any(remainder):
        if len(digits) >= m:
            raise AssertionError("A peeling step failed to eliminate a coordinate")
        before_nonzero = sum(x != 0 for x in remainder)
        X = max(map(abs, remainder))
        numerators = []
        for value in remainder:
            numerator, queries = _dyadic_lower(value, X, D)
            numerators.append(numerator)
            dyadic_queries += queries
        rows = [[S if j == i else 0 for j in range(m)] + [0]
                for i in range(m)]
        rows.append([v * C for v in numerators] + [D])
        reduced, lll_iterations = _exact_lll(rows)
        vector = reduced[0]
        # Exactly the sufficient norm bound used in lemma peel.
        assert 16 * radius * radius * sum(v * v for v in vector) <= S * S
        assert vector[-1] % D == 0
        q = vector[-1] // D
        assert q != 0
        if q < 0:
            q = -q
            vector = [-v for v in vector]
        assert 1 <= q <= C
        z = []
        for value, v in zip(numerators, vector[:-1]):
            numerator = q * value * C - v
            assert numerator % S == 0
            z.append(numerator // S)
        assert max(map(abs, z)) <= q <= C
        assert max(abs(q * x / X - zi) for x, zi in zip(remainder, z)) <= epsilon
        lam = X / q
        new_remainder = [x - lam * zi for x, zi in zip(remainder, z)]
        assert max(map(abs, new_remainder)) <= epsilon * lam
        assert all(y == 0 for x, y in zip(remainder, new_remainder) if x == 0)
        after_nonzero = sum(x != 0 for x in new_remainder)
        assert after_nonzero < before_nonzero
        digits.append(tuple(z))
        scales.append(lam)
        rounds.append({"nonzero_before": before_nonzero, "nonzero_after": after_nonzero,
                       "q_bits": q.bit_length(),
                       "digit_bits": max(abs(v).bit_length() for v in z),
                       "lll_iterations": lll_iterations})
        remainder = new_remainder
    result = [0] * m
    for z in digits:
        result = [base * value + zi for value, zi in zip(result, z)]
    # The exact decomposition is an independent arithmetic postcondition.
    assert all(sum((lam * z[i] for lam, z in zip(scales, digits)), Q(0)) == w[i]
               for i in range(m))
    trace = {"dimension": m, "radius": radius, "rounds": len(digits),
             "round_details": rounds, "grid_bits": grid_bits,
             "C_bits": C.bit_length(), "dyadic_comparisons": dyadic_queries,
             "comparison_bound": m * m * (grid_bits + 2),
             "maximum_output_bits": max(abs(v).bit_length() for v in result),
             "output_bit_bound": m * base.bit_length() + C.bit_length() + 2}
    assert dyadic_queries <= trace["comparison_bound"]
    assert trace["maximum_output_bits"] <= trace["output_bit_bound"]
    return (tuple(result), trace) if with_trace else tuple(result)


def ft_backend(weights):
    """Apex-forest backend: covers all {-1,0,1}-coefficient forms uniformly."""
    result = compress_signs(weights, max(1, len(weights)))
    if any(Q(w) <= 0 for w in weights) or any(z <= 0 for z in result):
        raise ValueError("Apex weights must be positive; coordinate signs must survive")
    return result


def check():
    rng = random.Random(3801)
    cases = [(), (0,), (1,), (0, 0, 0), (1, 2, 3), (1, 2, 3, 6),
             (1, Q(1, 2**180), -Q(1, 2**181)),
             (1, 2**2048 + 1, Q(2**2048 - 1, 3)),
             (1, Q(3, 7), Q(3, 7) + Q(1, 2**220)),
             (1, Q(3, 7), Q(3, 7) - Q(1, 2**220))]
    for _ in range(32):
        d = rng.randrange(1, 5)
        cases.append(tuple(Q(rng.randrange(-12, 13), rng.randrange(1, 15))
                           for _ in range(d)))
    comparisons = zero_forms = 0
    traces = []
    for w in cases:
        d, M = len(w), max(1, len(w))
        z, trace = compress_signs(w, M, with_trace=True)
        for b in product(range(-M, M + 1), repeat=d):
            if sum(map(abs, b)) > M:
                continue
            original = sum((Q(a) * Q(x) for a, x in zip(b, w)), Q(0))
            short = sum(a * x for a, x in zip(b, z))
            assert sign(original) == sign(short), (w, z, b)
            comparisons += 1
            zero_forms += original == 0
        traces.append(trace)
    # This uses the uniform backend on actual matrices with >2 chords.
    from research.stage38.cycle_compression import compress_local, audit_all_minors
    matrix_checks = []
    for d in (4, 5, 6):
        # Deleting row zero leaves a tree: r_i--c_i and r_i--c_(i+1).
        a = [[Q(0) for _ in range(d)] for _ in range(d)]
        a[0] = [Q(2**180 + j + 1, 2*j + 1) for j in range(d)]
        for i in range(1, d):
            a[i][i - 1] = Q((-1)**i, i + 1)
            a[i][i] = Q(1, i + 2)
        short, record = compress_local(a, backend=ft_backend, apex=0)
        result = audit_all_minors(a, short)
        matrix_checks.append({"rows": d, "columns": d,
                              "chords": len(record["chords"]), "minor_audit": result})
    return {"dependencies": "Python standard library only",
            "algorithm": "bounded dyadic peeling + exact short LLL",
            "vectors": len(cases), "all_bounded_integer_form_checks": comparisons,
            "zero_form_checks": zero_forms, "vector_traces": traces,
            "uniform_backend_matrix_checks": matrix_checks,
            "scope": "Reference FT implementation and exact finite audits; LLL and full LP runtime are not Lean-formalized."}


if __name__ == "__main__":
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    result = check()
    Path(__file__).with_name("ft_compression_checks.json").write_text(
        json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "vector_traces"},
                     ensure_ascii=False, indent=2))
