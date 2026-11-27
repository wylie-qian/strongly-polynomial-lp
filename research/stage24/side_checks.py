"""Exact finite checks for the compressed thresholds in side-audit.md."""

from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage16.check_basis import box_maxima
from research.stage17.check_compress import ShortAnswers, dot
from research.stage24.calibration import ProjectionAnswers


def check_thresholds():
    m = 4
    beta = 2**(m//2)
    mtype, grid, cutoff = 2**48, 2**10, 41
    inverse_epsilon = 100*(m+1)*mtype
    peel_constant = 2**(m*(m+1)) * (2*inverse_epsilon)**(m+1)
    termination = 100*mtype*peel_constant
    base = 10*mtype*(m*termination+3)
    old = tuple(-digit*base**i for i, digit in enumerate((1, 7, 11, 19), 1))
    nearest_plane = ShortAnswers(old, grid, mtype)
    projection = ProjectionAnswers(old, grid, mtype)
    learned = tuple(nearest_plane.answer(value) for value in old)
    assert learned == tuple(projection.answer(value) for value in old)

    thresholds = set()
    combinations = 0
    for target in product(range(1, beta+1), repeat=m):
        thresholds.add(-dot(target, learned))
        for matching in ((0, 0, 0, 0), (1, 0, 1, 0), (0, 1, 0, 1)):
            coefficients = tuple(a+b for a, b in zip(target, matching, strict=True))
            for residual in (F(0), -F(1, grid)):
                original = dot(coefficients, old) + residual
                expected = dot(coefficients, learned) + residual
                assert nearest_plane.answer(original) == projection.answer(original) == expected
                combinations += 1

    ordered = sorted(thresholds)
    assert len(ordered) == beta**m
    assert ordered[0] > cutoff
    assert all(hi-lo > 2*cutoff for lo, hi in zip(ordered, ordered[1:]))
    return combinations, len(ordered)


def check_short_labels():
    count = 0
    for side in (1, -1):
        cases = (
            (((1, 0, 0, 0), (0, 0, 0, 1)), (1, -1)),
            (((0, 1, 0, 0), (0, 0, 1, 0)), (-1, 1)),
            (((1, side, 0, 0), (0, 0, -side, 1)), (side, side)),
        )
        for table, expected in cases:
            heights = box_maxima(table, -F(1, 2000), F(2))
            assert tuple(1 if h >= F(1, 4) else -1 for h in heights[:2]) == expected
            count += 1
    return count


if __name__ == "__main__":
    combinations, thresholds = check_thresholds()
    print(json.dumps({"recoded_linear_combinations": combinations,
                      "distinct_targets": thresholds,
                      "label_cases": check_short_labels()}, sort_keys=True))
