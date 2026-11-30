#!/usr/bin/env python3
"""Exact survival/selection-drift checks; no new LP complexity claim.

The existing entropy.py is imported without modification.  These checks use
finite cash interfaces, not a claim of canonical LP reachability.  The old
Stage31 counting reduction is referenced in the accompanying note, not rebuilt.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as F
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from entropy import exponent, kl_power, normalize, prod, push, reward_power


def conditioned_step(p, q, multiplier, kernel, accepted):
    z = sum(pi * mi for pi, mi in zip(p, multiplier))
    posterior = [pi * mi / z for pi, mi in zip(p, multiplier)]
    pn, raw_q = push(posterior, kernel), push(q, kernel)
    likelihood = [sum(row[j] for j in accepted) for row in kernel]
    survival = sum(qi * li for qi, li in zip(q, likelihood))
    assert survival > 0
    qn = [qi / survival if j in accepted else F(0) for j, qi in enumerate(raw_q)]
    backward = [qi * li / survival for qi, li in zip(q, likelihood)]
    qjoint = [q[i] * kernel[i][j] / survival if j in accepted else F(0)
              for i in range(len(q)) for j in range(len(pn))]
    pjoint = [posterior[i] * kernel[i][j]
              for i in range(len(q)) for j in range(len(pn))]
    degree = exponent([q, qn, backward, qjoint])
    drift = prod((qi / pi) ** int(degree * (bi - qi))
                 for qi, pi, bi in zip(q, posterior, backward) if qi)
    initial = kl_power(q, p, degree)
    terminal = kl_power(qn, pn, degree)
    joint = kl_power(qjoint, pjoint, degree)
    gap = joint / terminal
    assert gap >= 1
    reward = reward_power(q, multiplier, degree)
    assert reward * terminal * survival ** degree * gap == z ** degree * initial * drift
    assert reward * terminal * survival ** degree <= z ** degree * initial * drift
    return {"p": pn, "q": qn, "z": z, "survival": survival,
            "backward": backward, "likelihood": likelihood,
            "degree": degree, "drift_power": drift, "gap_power": gap}


def random_checks():
    rng = Random(3737)
    checked = 0
    for size in (2, 3, 4):
        for _ in range(40):
            p = normalize([F(rng.randrange(1, 9)) for _ in range(size)])
            counts = [1] * size
            for _ in range(6 - size):
                counts[rng.randrange(size)] += 1
            q = [F(x, 6) for x in counts]
            multiplier = [F(rng.randrange(1, 12), 8) for _ in range(size)]
            z = sum(pi * mi for pi, mi in zip(p, multiplier))
            if z > 1:
                multiplier = [mi / z for mi in multiplier]
            kernel = []
            for _ in range(size):
                row = [F(0)] * 3
                row[rng.randrange(3)] += F(1, 2)
                row[rng.randrange(3)] += F(1, 2)
                kernel.append(row)
            accepted = {rng.randrange(3)}
            if not sum(qi * sum(row[j] for j in accepted) for qi, row in zip(q, kernel)):
                accepted = {0, 1, 2}
            conditioned_step(p, q, multiplier, kernel, accepted)
            checked += 1
    return checked


def memoized_bits():
    truth = (1, 0, 1)
    states = [(parent, ()) for parent in range(3)]
    p, q = [F(1, 5), F(2, 5), F(2, 5)], [F(1, 3)] * 3
    p0, q0 = p[:], q[:]
    survival_product, cash_ratio = F(1), F(1)
    reward = F(1)
    rows = []
    for t in range(6):
        multiplier = [F(6 + (parent + 2 * sum(bits) + t) % 7, 8)
                      for parent, bits in states]
        z = sum(pi * mi for pi, mi in zip(p, multiplier))
        if z > 1:
            multiplier = [mi / z for mi in multiplier]
        if t < len(truth):
            next_states = [(parent, bits + (bit,)) for parent, bits in states for bit in (0, 1)]
            kernel = [[F(j // 2 == i, 2) for j in range(2 * len(states))]
                      for i in range(len(states))]
            accepted = {j for j, (_, bits) in enumerate(next_states) if bits[-1] == truth[t]}
        else:
            # Reuse the same full support assignment. No repeated guessing.
            next_states = states[:]
            kernel = [[F(i == j) for j in range(len(states))] for i in range(len(states))]
            accepted = set(range(len(states)))
        result = conditioned_step(p, q, multiplier, kernel, accepted)
        assert len(set(result["likelihood"])) == 1
        assert result["backward"] == q and result["drift_power"] == 1
        assert result["gap_power"] == 1
        reward *= reward_power(q, multiplier, 3)
        survival_product *= result["survival"]
        cash_ratio *= result["z"]
        rows.append({"step": t, "old_states": len(states), "new_states": len(next_states),
                     "survival": str(result["survival"]), "selection_drift": 0})
        states, p, q = next_states, result["p"], result["q"]
    assert survival_product == F(1, 8)
    assert reward * kl_power(q, p, 3) * survival_product ** 3 == cash_ratio ** 3 * kl_power(q0, p0, 3)
    return {"fixed_transition_rule": "append a fair bit until depth three, then retain the stored word",
            "hidden_word": truth, "survival_product": str(survival_product),
            "total_support_cost": "3 log(2)", "post_revelation_extra_cost": 0,
            "whole_execution_identity": True, "trace": rows,
            "scope": "finite cash/guessing protocol; explicit state count grows as 2^number_of_revealed_bits"}


def two_step_drift():
    reports = []
    for bits in (4, 16):
        small = F(1, 2 ** bits)
        p0, q0 = [small, 1 - small], [F(1, 2), F(1, 2)]
        # First guess is fair, independent of the legacy parent state.
        k1 = [[F(1, 2), F(1, 2), F(0), F(0)],
              [F(0), F(0), F(1, 2), F(1, 2)]]
        first = conditioned_step(p0, q0, [F(1), F(1)], k1, {0, 2})
        assert first["survival"] == F(1, 2) and first["drift_power"] == 1
        # Second guess is zero for parent 0 and one for parent 1. The
        # hidden second bit is zero. This leaves the same total survival
        # 1/2 but gives parent-dependent success probabilities (1,1,0,0).
        k2 = [[F(i == j) for j in range(4)] for i in range(4)]
        second = conditioned_step(first["p"], first["q"], [F(1)] * 4, k2, {0, 1})
        assert second["survival"] == F(1, 2)
        assert second["likelihood"] == [1, 1, 0, 0]
        degree = 2
        naive_bound = kl_power(q0, p0, degree) / (
            kl_power(second["q"], second["p"], degree) * F(1, 4) ** degree)
        assert naive_bound == F(1, 2 ** bits - 1) < 1
        assert second["degree"] == 2
        assert second["drift_power"] == 2 ** bits - 1
        assert naive_bound * second["drift_power"] == 1
        reports.append({"wallet_bits": bits, "two_survival_rates": ["1/2", "1/2"],
                        "exp_twice_naive_bonus_upper_bound": str(naive_bound),
                        "actual_bonus_factor": "1", "exp_twice_missing_selection_drift": str(second["drift_power"]),
                        "corrected_identity": True})
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", type=Path)
    args = parser.parse_args()
    report = {"arithmetic": "exact Fraction; all logarithmic equalities cleared by integer exponents",
              "general_survival_identity_checks": random_checks(),
              "constant_parent_survival_protocol": memoized_bits(),
              "two_step_parent_dependent_survival": two_step_drift(),
              "counting_obstruction_reference": "research/stage31/catalog.md: precise cofactor threshold marginals only",
              "new_general_lp_bound_claimed": False}
    if args.record:
        args.record.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
