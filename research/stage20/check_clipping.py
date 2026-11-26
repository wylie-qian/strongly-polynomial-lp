"""Replay the independent 13,824-case Stage20 clipping audit.

This checks the already reviewed finite boundary family. It does not test
or claim a bound on the number of long steps. Energy is imported directly
from the Stage19 finite-market definition; clipping and blocked-coordinate
deletion are constructed independently here.
"""

from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research/stage19"))
from submodular_certificate import energy


def run_checks():
    bound = 1
    words = [(0, *a) for a in product((None, -1, 0, 1), repeat=2)]
    prices = [(0, *a) for a in product(range(-bound, bound + 1), repeat=2)]
    cases = descents = blocked_descents = 0
    for a, b, price, sign, mask in product(words, words, prices, (-1, 1), range(1, 4)):
        coordinates = tuple(i + 1 for i in range(2) if mask >> i & 1)
        active = tuple(i for i in coordinates if sign * price[i] < bound)
        raw = tuple(p + sign * int(i in coordinates) for i, p in enumerate(price))
        clipped = tuple(max(-bound, min(bound, p)) for p in raw)
        deleted = tuple(p + sign * int(i in active) for i, p in enumerate(price))
        assert clipped == deleted

        initial_energy = energy((a,), (b,), price)
        raw_energy = energy((a,), (b,), raw)
        clipped_energy = energy((a,), (b,), clipped)
        assert clipped_energy <= raw_energy
        if Fraction(raw_energy - initial_energy) < Fraction(-3, 8):
            assert active
            assert Fraction(clipped_energy - initial_energy) < Fraction(-3, 8)
            descents += 1
            blocked_descents += len(active) < len(coordinates)
        cases += 1

    assert (cases, descents, blocked_descents) == (13824, 2040, 128)
    return {
        "scope": "Independent finite boundary audit; no bound on the number of long steps.",
        "dimension": 3,
        "box_bound": bound,
        "candidate_pool_sizes": [1, 1],
        "nonanchor_demand_alphabet": [None, -1, 0, 1],
        "prices": "All anchor-zero integer prices in [-1,1]^3.",
        "directions": "Both signs on every nonempty subset of the two nonanchor coordinates.",
        "boundary_cases": cases,
        "strict_descent_cases": descents,
        "strict_descent_with_blocked_coordinates": blocked_descents,
        "deleting_blocked_coordinates_equals_clipping": "passed",
        "clipping_energy_nonincrease": "passed",
        "strong_descent_retained": "passed",
    }


if __name__ == "__main__":
    result = run_checks()
    Path(__file__).with_name("check_clipping.json").write_text(
        json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    )
    print(json.dumps(result, ensure_ascii=False, indent=2))
