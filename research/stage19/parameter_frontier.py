"""Numerical exploration of the unchanged k-slot quantile-tail template.

Default run needs only Python's standard library and reevaluates stored search
points.  --search additionally uses scipy differential_evolution to look for
better points.  Floating-point candidates are NOT a certified global optimum
or a new exponent theorem.  No ledger uses these approximate improvements.
"""

import argparse
import json
import math
from pathlib import Path


CANDIDATES = {
    2: (0.3100576012309825, 1.4879670724288128, 0.04410016630893181),
    3: (0.22820654242010235, 1.8035402824437505, 0.0657475987447091),
    4: (0.1806805416903306, 2.0043431849807356, 0.06758111596761246),
    5: (0.14947542061521593, 2.1086496226341476, 0.059739944844434685),
    6: (0.12762135016611872, 2.144955753954903, 0.049111581256997584),
    7: (0.11158125715732227, 2.142962000659399, 0.03886701595437872),
    8: (0.09933654651661891, 2.123363708543852, 0.030095329678040118),
    9: (0.08967715365703031, 2.097546923466509, 0.022960906575470834),
}


def evaluate(point, slots):
    delta, root_boost, eta = point
    boost = root_boost**2
    normalizer = 1 + (boost - 1) * delta
    leaf = root_boost / normalizer
    if leaf <= 1:
        return None
    density = boost / normalizer
    hit = -math.expm1(slots * math.log1p(-delta))
    epsilon = hit * math.log1p(eta) + (1 - hit) * math.log1p(-eta)
    if epsilon <= 0:
        return None
    gain_plus_bad = hit * (math.log1p(eta) - math.log1p(-eta))
    future_density = density**(slots + 1)
    current_density = density**slots / delta

    def offset(branching):
        # Optimal continuous investment is c=1/(r+1).  This is only a
        # numerical relaxation; actual exact dyadic choices need certificates.
        return (math.log1p(branching) + branching * math.log1p(1 / branching)
                + math.log1p(eta))

    def slack(branching):
        penalty = offset(branching)
        return branching * epsilon / 2 - (
            future_density * gain_plus_bad + penalty
            + 2 * math.sqrt(current_density * penalty * gain_plus_bad))

    high = 1000.0
    while slack(high) <= 0 and high < 1e18:
        high *= 10
    if high >= 1e18:
        return None
    low = 1.0
    for _ in range(100):
        middle = (low + high) / 2
        if slack(middle) > 0:
            high = middle
        else:
            low = middle
    branching = high
    exponent = math.log(branching) / math.log(leaf)
    transfer = future_density + math.sqrt(
        current_density * offset(branching) / gain_plus_bad)
    rho = future_density / transfer
    reserve = density**slots / (transfer * delta)
    return {
        "slots": slots, "delta": delta, "root_boost": root_boost,
        "eta": eta, "branching_continuous": branching,
        "leaf_factor": leaf, "tree_exponent": exponent,
        "transfer": transfer, "rho": rho, "reserve": reserve,
        "mass": 1 + reserve / (1 - rho), "epsilon": epsilon,
        "scalar_register_exponent": 8 + 5 * slots + slots * exponent,
        "explicit_short_arithmetic_exponent": 12 + 5 * slots + slots * exponent,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--search", action="store_true")
    args = parser.parse_args()
    points = dict(CANDIDATES)
    if args.search:
        from scipy.optimize import differential_evolution
        for slots in points:
            def objective(point):
                result = evaluate(point, slots)
                return result["explicit_short_arithmetic_exponent"] if result else 1e8
            result = differential_evolution(
                objective, [(1 - 2**(-1 / slots) + 1e-5, 0.49),
                            (1.01, 10), (0.0001, 0.95)],
                seed=42, popsize=15, tol=1e-8, maxiter=300,
            )
            points[slots] = tuple(float(x) for x in result.x)
    table = [evaluate(points[slots], slots) for slots in sorted(points)]
    assert all(result is not None for result in table)
    original_a = math.log(22037) / math.log(10855000 / 8369849)
    output = {
        "scope": "floating-point search of an unchanged proof template; no global optimality claim",
        "not_used_to_change_certified_constants": True,
        "radius_bit_exponent": 4,
        "candidates": table,
        "old_certified_a": original_a,
        "old_certified_explicit_short_exponent": 32 + 4 * original_a,
        "counterfactuals_not_algorithms": {
            "same_a_history_power_three_register": 24 + 3 * original_a,
            "same_a_history_power_three_explicit_short": 28 + 3 * original_a,
            "same_a_radius_bits_N_squared_register": 18 + 4 * original_a,
            "same_a_radius_bits_N_squared_explicit_short": 20 + 4 * original_a,
        },
    }
    Path(__file__).with_name("parameter_frontier.json").write_text(
        json.dumps(output, indent=2, sort_keys=True) + "\n")
    print(json.dumps(output, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
