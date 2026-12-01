#!/usr/bin/env python3
"""Choose bases on compressed augmented H, verify certificates on original LP.

Uses Stage15's small-instance basis enumeration only as an audit solver.
This enumeration is NOT the polynomial LP backend in the mathematical bound.
"""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import json
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage15.check_certificates import choose_on_short, reconstruct_and_verify
from research.stage38.cycle_compression import compress_blocks, audit_all_minors
from research.stage38.ft_compression import ft_backend


def check():
    rng = random.Random(3802)
    cases = []
    for status in ("optimal", "infeasible", "unbounded"):
        n = 5
        h = [[Q(0) for _ in range(n + 1)] for _ in range(n)]
        for i in range(n - 1):
            h[i][i], h[i][i+1] = Q(-1), Q(1)
        h[0][0] = Q(1)
        h[0][1] = Q(-1 if status == "unbounded" else 1)
        h[0][-1] = Q(-1 if status == "infeasible" else 1)
        h[-1][:-1] = [Q(-1 if status == "unbounded" else 1)] * n
        cases.append((h, status))
    for _ in range(36):
        n = rng.randrange(3, 6)
        h = [[Q(0) for _ in range(n + 1)] for _ in range(n)]
        for i in range(n - 1):
            h[i][i] = Q(rng.choice((-3, -2, -1, 1, 2, 3)), rng.randrange(1, 6))
            h[i][i+1] = Q(rng.choice((-3, -2, -1, 1, 2, 3)), rng.randrange(1, 6))
        h[0][-1] = Q(rng.choice((-1, 1)), rng.randrange(1, 6))
        h[-1][:-1] = [Q(rng.randrange(-5, 6), rng.randrange(1, 5)) for _ in range(n)]
        if len(cases) % 3 == 0:
            row_scale = [Q(2**(120 + 11*i) + 1, i + 1) for i in range(n)]
            col_scale = [Q(j + 1, 2**(80 + 7*j) + 1) for j in range(n + 1)]
            h = [[x * row_scale[i] * col_scale[j] for j, x in enumerate(row)]
                 for i, row in enumerate(h)]
        cases.append((h, None))
    counts, minors, zeros, changed, largest_chords = Counter(), 0, 0, 0, 0
    fixtures = []
    for number, (original, expected) in enumerate(cases):
        assert original[-1][-1] == 0
        short, records = compress_blocks(original, backend=ft_backend)
        largest_chords = max(largest_chords, *(len(r["chords"]) for r in records))
        checked, zero = audit_all_minors(original, short)
        minors += checked
        zeros += zero
        choice = choose_on_short(short)
        if expected:
            assert choice.status == expected
        old_certificate = reconstruct_and_verify(original, choice)
        short_certificate = reconstruct_and_verify(short, choice)
        changed += old_certificate != short_certificate
        counts[choice.status] += 1
        if number < 3:
            fixtures.append({"status": choice.status, "original_augmented_matrix": original,
                             "short_augmented_matrix": short,
                             "original_certificate": old_certificate,
                             "basis_rows": choice.rows, "basis_columns": choice.columns})
    return {"LPs": len(cases), "statuses": dict(counts), "all_minor_checks": minors,
            "zero_minor_checks": zeros, "largest_block_chord_count": largest_chords,
            "certificates_with_changed_original_values": changed, "fixtures": fixtures,
            "scope": "Actual standard-form LP certificates verified at original coefficients; short LP basis enumeration is an audit only."}


if __name__ == "__main__":
    result = check()
    Path(__file__).with_name("lp_transfer_checks.json").write_text(
        json.dumps(result, default=str, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps({k:v for k,v in result.items() if k != "fixtures"}, ensure_ascii=False, indent=2))
