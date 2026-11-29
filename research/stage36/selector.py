#!/usr/bin/env python3
"""Exact checks for Stage36 pivot aggregation and observable refund pooling.

This reference checks finite algebraic identities with Fraction.  It does not
implement the fast rectangular multiplication theorem or a new general price
tree.  The refund counterexamples concern the stated cash interface; they are
not asserted to be canonical zero-history LP runs.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
from random import Random


def prod(xs):
    out = F(1)
    for x in xs:
        out *= x
    return out


def rank(a):
    a = [list(map(F, row)) for row in a]
    r = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        d = a[r][j]
        a[r] = [x / d for x in a[r]]
        for i in range(r + 1, len(a)):
            d = a[i][j]
            if d:
                a[i] = [x - d * y for x, y in zip(a[i], a[r])]
        r += 1
        if r == len(a):
            break
    return r


def factorized_kernel_checks():
    cases = []
    outputs = 0
    for n, k in product((2, 3), (4, 5, 6)):
        cut = k // 2
        left = list(product(range(n), repeat=cut))
        right = list(product(range(n), repeat=k - cut))
        raw = [F(b + 1) for b in range(n)]
        weights = [x / sum(raw) for x in raw]
        factors = [
            [[F(3 + (ell * 17 + i * 7 + b * 5) % 19,
                 5 + ell + b) for b in range(n)] for i in range(n)]
            for ell in range(k)
        ]
        a = [[weights[b] * prod(factors[ell][i][b]
                               for ell, i in enumerate(t))
              for b in range(n)] for t in left]
        bmat = [[prod(factors[cut + ell][i][b]
                     for ell, i in enumerate(t))
                 for t in right] for b in range(n)]
        for i, ltuple in enumerate(left):
            for j, rtuple in enumerate(right):
                # Ordinary exact multiplication is the verification backend.
                matrix_value = sum(a[i][b] * bmat[b][j] for b in range(n))
                direct_value = sum(
                    weights[b] * prod(factors[ell][x][b]
                                      for ell, x in enumerate(ltuple + rtuple))
                    for b in range(n)
                )
                assert matrix_value == direct_value
                outputs += 1
        cases.append({"n": n, "slots": k,
                      "matrix_dimensions": [len(left), n, len(right)],
                      "exact_outputs": len(left) * len(right)})
    return {"cases": cases, "exact_outputs": outputs,
            "reference_backend": "ordinary rational matrix multiplication",
            "fast_bound_scope": "supplied factorized kernel only"}


def refund_coupling_checks():
    rows = []
    for m in (2, 4, 8):
        # Incoming child cash is one per group; outgoing cash is Z <= 1.
        # A spare account can absorb the difference if exact total cash
        # conservation, rather than nonincrease, is required.
        for shift in (1, 2):
            mu = [[F(1, i + j + 2 + shift) for j in range(m)]
                  for i in range(m)]
            after = [[F(1, 2) + x / 2 for x in row] for row in mu]
            assert all(0 < x <= 1 for row in mu for x in row)
            assert rank(mu) == m
            assert rank(after) == m
            cash_in = F(m * m)
            cash_out = sum(sum(row) for row in mu)
            assert cash_out <= cash_in
            rows.append({"half_menu_values": m, "shift": shift,
                         "initial_fixed_pivot_rank": 1,
                         "refund_rank": m, "new_wallet_rank": m,
                         "cash_in": str(cash_in),
                         "cash_out": str(cash_out),
                         "balancing_cash": str(cash_in - cash_out)})
    slices = [
        [[F(1, 2) + F(1, 2 * (i + j + 2 + shift))
          for j in range(2)] for i in range(2)]
        for shift in (1, 2)
    ]
    ratio = [[slices[0][i][j] / slices[1][i][j]
              for j in range(2)] for i in range(2)]
    determinant = ratio[0][0] * ratio[1][1] - ratio[0][1] * ratio[1][0]
    assert determinant != 0
    return {"fixed_pivot_slices": rows,
            "two_pivot_ratio": [[str(x) for x in row] for row in ratio],
            "two_pivot_ratio_determinant": str(determinant),
            "scope": "nonnegative cash-conserving refund interface, not a canonical LP trace",
            "not_a_data_structure_lower_bound": True}


def pooling_checks():
    rng = Random(3601)
    checked = 0
    for m in range(2, 7):
        for _ in range(80):
            raw = [rng.randrange(1, 12) for _ in range(m)]
            p = [F(x, sum(raw)) for x in raw]
            counts = [0] * m
            degree = rng.randrange(1, 13)
            for _ in range(degree):
                counts[rng.randrange(m)] += 1
            q = [F(x, degree) for x in counts]
            mu = [F(rng.randrange(0, 21), 7) for _ in range(m)]
            average = sum(x * y for x, y in zip(p, mu))
            if average > 1:
                mu = [x / average for x in mu]
            average = sum(x * y for x, y in zip(p, mu))
            assert 0 <= average <= 1
            for kappa in (F(1, 3), F(1), F(3)):
                # Exponentiated weighted AM-GM certificate, with no logarithm
                # or floating-point comparison in this check.
                lhs = (1 + kappa * average) ** degree
                rhs = prod(((1 + kappa * mu[i]) * p[i] / q[i]) ** counts[i]
                           for i in range(m) if counts[i])
                assert lhs >= rhs
                checked += 1
    entropy_cases = []
    for bits in (1, 4, 16, 64, 256):
        p = [F(1, 2 ** bits), 1 - F(1, 2 ** bits)]
        mu = [F(2 ** bits), F(0)]
        average = sum(x * y for x, y in zip(p, mu))
        assert average == 1
        original_factor, pooled_factor = 1 + mu[0], 1 + average
        ratio = original_factor / pooled_factor
        assert 2 ** (bits - 1) < ratio <= 2 ** bits
        entropy_cases.append({"prior_bits": bits,
                              "original_bonus_factor": str(original_factor),
                              "pooled_bonus_factor": str(pooled_factor),
                              "factor_ratio": str(ratio),
                              "strict_lost_log_lower_bound": f"({bits}-1)*log(2)"})
    return {"exact_weighted_amgm_checks": checked,
            "necessary_entropy_loss": entropy_cases,
            "runtime_for_explicit_refund_list": "O(number of accounts) scalar operations"}


def isotonic_nonincreasing(values):
    blocks = []
    for value in values:
        blocks.append([F(value), 1])
        while len(blocks) >= 2 and blocks[-2][0] < blocks[-1][0]:
            right_value, right_count = blocks.pop()
            left_value, left_count = blocks.pop()
            size = left_count + right_count
            blocks.append([(left_count * left_value + right_count * right_value) / size,
                           size])
    return [mean for mean, size in blocks for _ in range(size)]


def prefix_pooling_checks():
    checked = 0
    for values in product((F(0), F(1, 3), F(2, 3), F(1)), repeat=4):
        fitted = isotonic_nonincreasing(values)
        assert sum(fitted) == sum(values)
        assert all(fitted[i] >= fitted[i + 1] for i in range(3))
        for end in range(1, 5):
            assert prod(1 + x for x in fitted[:end]) >= prod(1 + x for x in values[:end])
            checked += 1
    before = [F(1, 4), F(1)]
    after = isotonic_nonincreasing(before)
    assert after == [F(5, 8), F(5, 8)]
    assert sum(after) == sum(before)
    old_weighted = (1 + before[0]) * (1 + before[1]) ** 99
    new_weighted = (1 + after[0]) * (1 + after[1]) ** 99
    assert new_weighted < old_weighted
    return {"uniform_cash_prefix_product_checks": checked,
            "nonuniform_analysis_counterexample": {
                "cash_weights": ["1/2", "1/2"],
                "analysis_weights": ["1/100", "99/100"],
                "refunds_before": [str(x) for x in before],
                "refunds_after": [str(x) for x in after],
                "exact_comparison": "(13/8)^100 < (5/4)*2^99"},
            "scope": "observable cash-weight prefix improvement does not imply true-analysis improvement"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", type=Path, help="write exact check summary as JSON")
    args = parser.parse_args()
    report = {
        "arithmetic": "Fraction only; no floating-point decisions",
        "fresh_factorized_kernel": factorized_kernel_checks(),
        "refund_coupling": refund_coupling_checks(),
        "pooled_refunds": pooling_checks(),
        "prefix_isotonic_refunds": prefix_pooling_checks(),
        "new_general_tree_rate_improvement": False,
        "scope": "algebra and cash-interface checks; neither a full LP price-tree implementation nor a general lower bound",
    }
    if args.record:
        args.record.parent.mkdir(parents=True, exist_ok=True)
        args.record.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
