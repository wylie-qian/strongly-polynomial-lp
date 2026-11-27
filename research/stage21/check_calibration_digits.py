"""Compare the two direct decoders with exhaustive closed-interval digit tests."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage17.check_compress import ShortAnswers
from research.stage17.real_trace import (
    RecodedRayCalibration, Restart, add_spreads, balanced_price, box_maxima,
    chart_signs, dyadic_log,
)


@dataclass(frozen=True)
class Result:
    digits: tuple[int, ...]
    kind: str
    grid_numerator: int | None = None


def power_floor(value: Fraction, base: Fraction, cap: int) -> tuple[int, Fraction]:
    """Return the capped logarithmic floor and the ratio left after division."""
    at_cap = base**cap
    if value >= at_cap:
        return cap, value / at_cap
    powers = [base]
    for _ in range(1, cap.bit_length()):
        powers.append(powers[-1] * powers[-1])
    bits = []
    remainder = value
    for power in reversed(powers):
        take = remainder >= power
        bits.append("1" if take else "0")
        if take:
            remainder /= power
    return int("".join(bits), 2), remainder


def direct_power(
    target: Fraction, scales: list[Fraction], cap: int, tolerance: int,
    terminal_base: Fraction, grid_bound: int,
) -> Result:
    """All inputs are positive power representations, including the target."""
    digits = []
    remainder = target
    for scale in scales:
        negative = remainder < 1
        magnitude = 1 / remainder if negative else remainder
        k, residue = power_floor(magnitude, scale, cap)
        if residue**tolerance > scale:
            if k >= cap or (scale / residue)**tolerance > scale:
                return Result(tuple(digits), "digit rejection")
            k += 1
            residue /= scale
        digits.append(-k if negative else k)
        remainder = 1 / residue if negative else residue
    negative = remainder < 1
    magnitude = 1 / remainder if negative else remainder
    if magnitude > terminal_base**grid_bound:
        return Result(tuple(digits), "terminal rejection")
    n, residue = power_floor(magnitude, terminal_base, grid_bound)
    if negative:
        n = -n - (residue != 1)
    return Result(tuple(digits), "success", n)


def direct_integer(
    target: int, scales: list[int], cap: int, tolerance: int,
    common_denominator: int, grid_bound: int,
) -> Result:
    """The target and scales have already been multiplied by q times Q."""
    digits = []
    remainder = target
    for scale in scales:
        floor = abs(remainder) // scale
        eligible = [digit for digit in (floor, floor + 1)
                    if digit <= cap and tolerance * abs(abs(remainder) - digit * scale) <= scale]
        if not eligible:
            return Result(tuple(digits), "digit rejection")
        digit, = eligible
        if remainder < 0:
            digit = -digit
        digits.append(digit)
        remainder -= digit * scale
    if abs(remainder) > common_denominator * grid_bound:
        return Result(tuple(digits), "terminal rejection")
    return Result(tuple(digits), "success", remainder // common_denominator)


def exhaustive(
    target: Fraction, scales: list[Fraction], cap: int, tolerance: int,
    terminal_base: Fraction, grid_bound: int,
) -> Result:
    """Translate both original inequalities to powers, testing every signed digit."""
    digits = []
    remainder = target
    for scale in scales:
        powered = remainder**tolerance
        allowed = [k for k in range(-cap, cap + 1)
                   if scale**(tolerance * k - 1) <= powered <= scale**(tolerance * k + 1)]
        if not allowed:
            return Result(tuple(digits), "digit rejection")
        digit, = allowed
        digits.append(digit)
        remainder /= scale**digit
    if not terminal_base**(-grid_bound) <= remainder <= terminal_base**grid_bound:
        return Result(tuple(digits), "terminal rejection")
    grid_point = max(n for n in range(-grid_bound, grid_bound + 1)
                     if terminal_base**n <= remainder)
    return Result(tuple(digits), "success", grid_point)


class DirectRayCalibration(RecodedRayCalibration):
    """Feed the direct integer decoder into the published two-ray cold-start example."""

    def __init__(self, positive, negative):
        super().__init__(positive, negative)
        # For m=1, C=2^2 (2/epsilon)^2 with 1/epsilon=200 M.
        c = 4 * (400 * self.mtype) ** 2
        self.learned_bound = 100 * self.mtype * c + 2

    def _request(self, magnitude):
        exponent = dyadic_log(magnitude)
        assert exponent is not None  # all minors of these rays are dyadic
        self.requests += 1
        bound = self.learned_bound if self.learned else 2
        decoded = direct_integer(self.q * exponent, [], 0, 10 * self.mtype, 1, self.q * bound)
        if decoded.kind == "terminal rejection":
            assert not self.learned and abs(exponent) <= self.learned_bound - 2
            self.learned = True
            self.restarts += 1
            self.requests += 1
            # The new singleton's peeling stops at H; its expansion has no scale.
            learned = direct_integer(
                self.q * exponent, [], 0, 10 * self.mtype, 1, self.q * self.learned_bound,
            )
            assert learned.kind == "success"
            self.engine = ShortAnswers((Fraction(learned.grid_numerator, self.q),),
                                       self.q, self.mtype)
            self.proxy_pairs.clear()
            raise Restart
        assert decoded.kind == "success"
        old = Fraction(decoded.grid_numerator, self.q)
        new = self.engine.answer(old)
        assert new is not None and Fraction(new).denominator == 1
        self.proxy_pairs[old] = int(new)
        return int(new)


def cold_runs() -> int:
    total = 0
    for side in (1, -1):
        small = Fraction(1, 2**40)
        positive, negative = [[1, side * small]], [[-side * small, 1]]
        histories = []
        for calibration in (RecodedRayCalibration(positive, negative),
                            DirectRayCalibration(positive, negative)):
            first, _, seen, _ = calibration.terminal_chart((0, 0))
            spreads = {}
            add_spreads(spreads, seen)
            _, next_price = balanced_price(spreads, 2)
            final, pivots, _, _ = calibration.terminal_chart(tuple(map(int, next_price)))
            maxima = box_maxima(final, -calibration.eps, Fraction(2))
            labels = tuple(1 if x >= Fraction(1, 4) else -1 for x in maxima[:2])
            assert labels == chart_signs(positive, negative, final, pivots, 2) == (side, side)
            histories.append((first, final, calibration.successful, labels, calibration.restarts,
                              calibration.requests))
        assert histories[0] == histories[1]
        assert histories[1][2] == [(0, 0), (40, 0)] and histories[1][4] == 1
        total += histories[1][5]
    return total


def main() -> None:
    counts = Counter()
    two = Fraction(2)
    # All-small values are d_i = q v_i.  Common-denominator rows include mixed signs.
    basis = (32, 7, -3)
    coefficients = ((2, -1, 1), (0, 1, 1))
    scale_values = [sum(c * d for c, d in zip(row, basis)) for row in coefficients]
    assert scale_values == [54, 4]
    for q_denom, cap, prefix in product((1, 2, 3), (0, 1, 3), (0, 1, 2)):
        grid_bound = 4
        scales = scale_values[:prefix]
        for q_target in range(-105, 106):
            target = q_denom * q_target
            params = (two**target, [two**s for s in scales], cap, 10, two**q_denom, grid_bound)
            ref = exhaustive(*params)
            assert direct_power(*params) == ref
            assert direct_integer(target, scales, cap, 10, q_denom, grid_bound) == ref
            counts["integer/" + ref.kind] += 1
    # A mixed power table represents q-grid terms and exact logs of non-dyadic rationals.
    z_basis = (Fraction(3), Fraction(5, 2), Fraction(1, 4))
    scale_products = [(z_basis[0]**2 / z_basis[2])**6, z_basis[1]**4 * z_basis[2]]
    for q_denom, cap, prefix, grid_bound in product((1, 2, 3), (1, 3), (0, 1, 2), (0, 4)):
        for z in (two**(-5), Fraction(1, 3), Fraction(1), Fraction(7, 3), *z_basis):
            for k in (-cap, 0, cap):
                target = z**q_denom * scale_products[0]**k
                params = (target, scale_products[:prefix], cap, 10, two**q_denom, grid_bound)
                ref = exhaustive(*params)
                assert direct_power(*params) == ref
                counts["mixed/" + ref.kind] += 1
    # Exact tolerance endpoints, both signs, clipping at cap, multiscale carries,
    # and scales exceeding the preprint's lower bound 100 M for M = 1.
    for direction, first, offset in product((-1, 1), (0, 1, 2, 3), (-12, -11, -10, 0, 10, 11, 12)):
        actual_sizes = [110, 101]
        target = direction * (first * actual_sizes[0] + offset)
        for prefix in (1, 2):
            params = (two**target, [two**s for s in actual_sizes[:prefix]], 2, 10, two, 11)
            ref = exhaustive(*params)
            assert direct_power(*params) == ref
            assert direct_integer(target, actual_sizes[:prefix], 2, 10, 1, 11) == ref
            counts["boundary/" + ref.kind] += 1
    assert set(result.rsplit("/", 1)[1] for result in counts) == {
        "success", "digit rejection", "terminal rejection",
    }
    print(f"{sum(counts.values())} exact cases")
    for label, count in sorted(counts.items()):
        print(f"{label}: {count}")
    print(f"2 matching cold LP runs, {cold_runs()} minor requests including initialization")


if __name__ == "__main__":
    main()
