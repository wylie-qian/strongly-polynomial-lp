"""Exact small-instance checks for cached scales and independent projection rounding."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage17.check_compress import bounded_signs, determinant, dot, lll, one, sign_round
from research.stage17.real_trace import RecodedRayCalibration, Restart, solve_square
from research.stage21.check_calibration_digits import (
    DirectRayCalibration, Result, direct_integer, direct_power, exhaustive,
)


class PowerTable:
    def __init__(self, base, cap):
        assert base > 1 and cap >= 0
        self.base = base
        self.cap = cap
        self.at_cap = base**cap
        powers = []
        power = base
        for _ in range(cap.bit_length()):
            powers.append(power)
            power *= power
        self.powers = tuple(powers)

    def capped_floor(self, value):
        assert value >= 1
        if value >= self.at_cap:
            return self.cap, value / self.at_cap
        quotient = 0
        for bit, power in reversed(tuple(enumerate(self.powers))):
            if value >= power:
                value /= power
                quotient |= 1 << bit
        return quotient, value


class CachedDigits:
    """Fixed combinations of learned values and lazily evaluated powers."""

    def __init__(self, coefficients, denominator, cap, tolerance, grid_bound, small=None):
        self.coefficients = coefficients
        self.denominator = denominator
        self.cap = cap
        self.tolerance = tolerance
        self.grid_bound = grid_bound
        self.integer_scales = None if small is None else tuple(
            dot(row, small) for row in coefficients
        )
        self.power_scales = None
        self.grid = None
        self.power_builds = 0

    def integer(self, target):
        assert self.integer_scales is not None
        return direct_integer(self.denominator * target, self.integer_scales, self.cap,
                              self.tolerance, self.denominator, self.grid_bound)

    def activate_powers(self, learned):
        if self.power_scales is not None:
            return
        self.power_scales = tuple(PowerTable(prod(z**e for z, e in zip(learned, row, strict=True)),
                                            self.cap) for row in self.coefficients)
        self.grid = PowerTable(F(2)**self.denominator, self.grid_bound)
        self.power_builds += 1

    def powered(self, target):
        assert self.power_scales is not None and self.grid is not None
        remainder = target**self.denominator
        digits = []
        for table in self.power_scales:
            negative = remainder < 1
            k, residual = table.capped_floor(1 / remainder if negative else remainder)
            if residual**self.tolerance > table.base:
                if k == table.cap or (table.base / residual)**self.tolerance > table.base:
                    return Result(tuple(digits), "digit rejection")
                k += 1
                residual /= table.base
            digits.append(-k if negative else k)
            remainder = 1 / residual if negative else residual
        negative = remainder < 1
        magnitude = 1 / remainder if negative else remainder
        if magnitude > self.grid.at_cap:
            return Result(tuple(digits), "terminal rejection")
        n, residual = self.grid.capped_floor(magnitude)
        if negative:
            n = -n - (residual != 1)
        return Result(tuple(digits), "success", n)


@dataclass(frozen=True)
class Certificate:
    coefficients: tuple[int, ...]
    residual: F


class ProjectionAnswers:
    """Use a common exact projection and certify the centered modular lift."""

    def __init__(self, basis, q, mtype):
        self.old = tuple(map(F, basis))
        self.q = q
        m = len(basis)
        self.bound = 2**(2*m+8) * (m+1)
        self.modulus = 2*self.bound + 1
        self.weights = tuple(int(q*x) for x in self.old)
        assert all(w == q*x for w, x in zip(self.weights, self.old, strict=True))
        limit = q*mtype * (1+2*(m+1)*self.bound)
        rounded = sign_round((*self.weights, q), limit)
        self.new = tuple(F(w, rounded[-1]) for w in rounded[:-1])
        rows = [tuple(q*x for x in one(i, m)) + (w,) for i, w in enumerate(self.weights)]
        self.lattice, _ = lll(rows)
        self.denominator = q**(2*m-2) * (q*q + dot(self.weights, self.weights)) if m else 1
        gram = [[F(dot(a, b)) for b in self.lattice] for a in self.lattice]
        assert self.denominator == determinant(gram)
        solution = solve_square(gram, [F(row[-1]) for row in self.lattice]) if m else ()
        assert solution is not None
        self.numerators = tuple(int(k*self.denominator) for k in solution)
        assert all(x == self.denominator*k for x, k in zip(self.numerators, solution, strict=True))
        self.basis_columns_mod = tuple(tuple((x//q) % self.modulus for x in row[:-1])
                                       for row in self.lattice)

    def coordinate_integers(self, scaled_target):
        return tuple((2*a*scaled_target + self.denominator) // (2*self.denominator)
                     for a in self.numerators)

    def certificate(self, old_answer):
        t = int(old_answer*self.q)
        assert t == old_answer*self.q
        digits = tuple(n % self.modulus for n in self.coordinate_integers(t))
        coefficients = []
        for column in zip(*self.basis_columns_mod):
            r = dot(column, digits) % self.modulus
            coefficients.append(r if r <= self.bound else r - self.modulus)
        residual = F(t - dot(coefficients, self.weights), self.q)
        if abs(residual) > self.bound:
            return None
        return Certificate(tuple(coefficients), residual)

    def answer(self, old_answer):
        cert = self.certificate(old_answer)
        if cert is not None:
            return dot(cert.coefficients, self.new) + cert.residual
        return None


def check_digits():
    count = 0
    powers_built = 0
    basis = (32, 7, -3)
    rows = ((2, -1, 1), (0, 1, 1))
    two = F(2)
    for n, cap, denominator in product(range(3), (0, 1, 3), (1, 2, 3)):
        coefficients = rows[:n]
        bank = CachedDigits(coefficients, denominator, cap, 7, 4, small=basis)
        for target in range(-106, 107):
            assert bank.integer(target) == direct_integer(
                denominator * target, [dot(row, basis) for row in coefficients], cap, 7,
                denominator, 4,
            )
            count += 1
        assert bank.power_builds == 0
        learned = tuple(two**d for d in basis)
        scales = [two**dot(row, basis) for row in coefficients]
        for target in range(-106, 107):
            bank.activate_powers(learned)
            result = bank.powered(two**target)
            assert result == direct_power(
                two**(denominator*target), scales, cap, 7, two**denominator, 4,
            )
            if abs(target) <= 12:
                assert result == exhaustive(two**(denominator*target), scales, cap, 7,
                                            two**denominator, 4)
            count += 1
        assert bank.power_builds == 1
        powers_built += bank.power_builds

    mixed = CachedDigits(rows, 2, 2, 5, 3)
    learned = (F(5), F(3, 2), F(6, 5))
    mixed.activate_powers(learned)
    scales = [prod(z**e for z, e in zip(learned, row, strict=True)) for row in rows]
    for numerator, denominator in product(range(1, 17), repeat=2):
        target = F(numerator, denominator)
        assert mixed.powered(target) == direct_power(target**2, scales, 2, 5, F(4), 3)
        count += 1
    return count, powers_built + mixed.power_builds


def check_projection():
    a = 2**380
    cases = ((), (F(a, 8),), (F(3*a+1, 8), F(-a+2, 8)),
             (F(a, 8), F(-2*a+27, 8), F(4*a-91, 8)),
             (F(33, 8), F(-25, 8), F(18, 8), F(0)),
             (F(74, 8), F(-27, 8), F(58, 8), F(0), F(25, 8)))
    successful = tests = 0
    for basis in cases:
        engine = ProjectionAnswers(basis, 8, 3)
        accepted = {}
        for weights in product((-1, 0, 1), repeat=len(basis)):
            for offset in (-24, -12, -4, -1, 0, 1, 4, 12, 24):
                target = dot(weights, basis) + F(offset, 8)
                cert = engine.certificate(target)
                assert cert is not None
                assert len(cert.coefficients) == len(basis)
                assert dot(cert.coefficients, basis) + cert.residual == target
                n = engine.coordinate_integers(int(8*target))
                full = tuple(dot(column, n)//8 for column in zip(*engine.lattice))[:-1]
                assert cert.coefficients == full
                assert abs(cert.residual) <= engine.bound
                norm_squared = dot(full, full) + cert.residual**2
                assert norm_squared <= 9*(len(basis)+9)*F(9, 4)**(2*len(basis))
                answer = engine.answer(target)
                assert answer == engine.answer(target)
                accepted[target] = answer
                successful += 1
        sample = tuple(sorted(accepted.items())[::max(1, len(accepted)//4)][:4])
        old, new = zip(*sample, strict=True)
        tests += bounded_signs((*old, 1), (*new, 1), 3)

    independent = ProjectionAnswers(cases[2], 8, 3)
    assert independent.answer(F(2**145)) is None
    assert independent.answer(F(-(2**145))) is None
    tie = ProjectionAnswers((F(1),), 8, 3)
    assert tie.coordinate_integers(8) == (1,)  # +1/2 goes upward.
    assert tie.coordinate_integers(-8) == (0,)  # -1/2 goes upward as well.
    return successful, tests


class ProjectedRayCalibration(DirectRayCalibration):
    def __init__(self, positive, negative):
        super().__init__(positive, negative)
        self.engine = ProjectionAnswers((), self.q, self.mtype)

    def _request(self, magnitude):
        try:
            return super()._request(magnitude)
        except Restart:
            self.engine = ProjectionAnswers(self.engine.old, self.q, self.mtype)
            raise


def check_cold():
    totals = []
    for side in (-1, 1):
        slope = F(side, 2**40)
        positive, negative = [[1, slope]], [[-slope, 1]]
        old = RecodedRayCalibration(positive, negative)
        new = ProjectedRayCalibration(positive, negative)
        for price in ((0, 0), (40, 0), (43, 0), (-1, 0)):
            assert old.terminal_chart(price) == new.terminal_chart(price)
        assert old.successful == new.successful
        assert old.restarts == new.restarts == 1
        totals.append(new.requests)
    return totals


if __name__ == "__main__":
    digits, power_banks = check_digits()
    projections, type_tests = check_projection()
    print(json.dumps({"cached_digits": digits, "power_banks": power_banks,
                      "projected_certificates": projections, "affine_type_tests": type_tests,
                      "cold_mother_requests": check_cold()}, sort_keys=True))
