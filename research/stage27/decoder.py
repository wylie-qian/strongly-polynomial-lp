"""Exact small-instance checks for deterministic modular mother-minor decoding."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import isqrt, prod
from pathlib import Path
from random import Random
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage15.block_intervals import solve_square
from research.stage15.check_cactus import independent_rows
from research.stage17.check_compress import dot, lll, minus, one, sign_round
from research.stage17.real_trace import Restart
from research.stage21.check_calibration_digits import direct_power
from research.stage24 import pooled
from research.stage24.calibration import Certificate
from research.stage25.calibration import IncrementalPowers, evaluate_digits, scaled_log
from research.stage26.basis import ShadowChart, check_chart, exact_labels, pow2, scaled_basis


@cache
def first_primes(count):
    """A deterministic sieve. Doubling stops at O(count log(2 count))."""
    limit = max(4, 2 * count)
    while True:
        flags = bytearray(b'\1') * (limit + 1)
        flags[:2] = b'\0\0'
        for p in range(2, isqrt(limit) + 1):
            if flags[p]:
                flags[p*p::p] = b'\0' * ((limit-p*p)//p+1)
        primes = tuple(i for i, prime in enumerate(flags) if prime)
        if len(primes) >= count:
            return primes[:count]
        limit *= 2


def reduce_in_span(basis):
    """Exercise square completion with the repository's exact reference LLL."""
    rank, dimension = len(basis), len(basis[0])
    if rank == dimension:
        return lll(basis)
    pivots = set(independent_rows(zip(*basis)))
    assert len(pivots) == rank
    height = 1 + max(sum(map(abs, row)) for row in basis)
    padding = (1 << dimension)*height**(rank+1) + 1
    completion = [tuple(padding*x for x in one(j, dimension))
                  for j in range(dimension) if j not in pivots]
    reduced, stars = lll([*basis, *completion])
    assert all(dot(row, row) < ((1 << dimension)*height)**2 for row in reduced[:rank])
    return reduced[:rank], stars[:rank]


@dataclass(frozen=True)
class Modulus:
    value: int
    basis: tuple
    primes: tuple
    ranks: tuple


def separating_modulus(weights, radius):
    """Keep every short congruence vector and discard lattice directions permanently."""
    n = len(weights)
    max_bits = max((abs(a).bit_length() for a in weights), default=1)
    primes = first_primes(max_bits + n.bit_length() + n + radius.bit_length() + 4)
    modulus = 1
    basis = [one(i, n) for i in range(n)]
    chosen, ranks = [], []
    discarded_squared = F(1)
    while True:
        if basis:
            basis, stars = reduce_in_span(basis)
        else:
            stars = []
        squared = [dot(star, star) for star in stars]
        count = max((j+1 for j, h in enumerate(squared) if h <= radius**2), default=0)
        discarded_squared *= prod(squared[count:])
        basis = basis[:count]
        ranks.append(count)
        assert discarded_squared * prod(squared[:count]) == modulus**2
        ratios = [divmod(dot(weights, row), modulus) for row in basis]
        assert all(remainder == 0 for _, remainder in ratios)
        quotient = [value for value, _ in ratios]
        pivot = next((j for j, value in enumerate(quotient) if value), None)
        if pivot is None:
            return Modulus(modulus, tuple(basis), tuple(chosen), tuple(ranks))

        prime = next(p for p in primes if quotient[pivot] % p)
        inverse = pow(quotient[pivot], -1, prime)
        old_pivot = basis[pivot]
        basis = [tuple(prime*a for a in row) if j == pivot else
                 minus(row, old_pivot, (quotient[j]*inverse) % prime)
                 for j, row in enumerate(basis)]
        modulus *= prime
        chosen.append(prime)


class ModularProjection:
    def __init__(self, weights, q, all_small=False):
        self.weights, self.q = tuple(weights), q
        n = len(self.weights)+1
        self.bound = (1 << (2*n+12))*(n+1)*(q+1)
        self.output_modulus = 2*self.bound+1
        self.separation = separating_modulus((*self.weights, 1), 2*n*self.bound)
        self.modulus = self.separation.value
        self.residues = tuple(a % self.modulus for a in (*self.weights, 1))
        self.scale = self.output_modulus
        lattice = [one(j, n)+(self.scale*a,) for j, a in enumerate(self.residues)]
        lattice.append((0,)*n+(self.scale*self.modulus,))
        basis, _ = lll(lattice)
        self.denominator = self.scale*self.modulus
        basis_rows = tuple(zip(*basis))
        inverse_column = solve_square(basis_rows, (0,)*n+(1,))
        self.numerators = tuple(int(x*self.denominator) for x in inverse_column)
        assert all(x*self.denominator == a for x, a in zip(inverse_column, self.numerators, strict=True))
        self.basis_rows = tuple(tuple(x % self.output_modulus for x in row) for row in basis_rows[:-1])
        self.learned_powers = (tuple(pow2(a) for a in self.weights)
                               if all_small and max(map(abs, self.weights), default=0) > self.bound
                               else None)

    def candidate(self, target):
        residue = target % self.modulus
        scaled = self.scale*residue
        rounded = [(2*a*scaled+self.denominator)//(2*self.denominator) % self.output_modulus
                   for a in self.numerators]
        positive = [dot(row, rounded) % self.output_modulus for row in self.basis_rows]
        short = tuple(x if x <= self.bound else x-self.output_modulus for x in positive)
        if dot(short, self.residues) % self.modulus == residue:
            return short[:-1], short[-1]
        return None

    def small_certificate(self, target):
        candidate = self.candidate(target)
        if candidate is None:
            return None
        coefficients, grid_numerator = candidate
        if self.learned_powers is None:
            accepted = target == dot(coefficients, self.weights)+grid_numerator
        else:
            accepted = pow2(target) == pow2(grid_numerator)*prod(
                z**c for z, c in zip(self.learned_powers, coefficients, strict=True))
        if accepted:
            return Certificate(coefficients, F(grid_numerator, self.q))
        return None


class PeeledResidual:
    """Use raw scalar powers to verify an exact encoded residual after the short lift."""

    def __init__(self, q, bound, learned_powers, digit_rows, prefix_denominators, scale_powers, grids):
        self.q, self.bound = q, bound
        self.learned_powers = tuple(learned_powers)
        self.denominator = prefix_denominators[-1] if prefix_denominators else 1
        cut = 4*q*(len(learned_powers)+1)*bound
        self.discrepancy_interval = pow2(-cut), pow2(cut)
        self.fractional_powers = tuple(
            z**self.denominator * prod(s**(-digit*(self.denominator//denominator))
                                       for s, digit, denominator in
                                       zip(scale_powers, row, prefix_denominators, strict=True))
            * pow2(-self.denominator*e)
            for z, row, e in zip(learned_powers, digit_rows, grids, strict=True)
        )

    def check(self, target_power, coefficients, grid_numerator):
        ratio = target_power*prod(z**(-c) for z, c in zip(
            self.learned_powers, coefficients, strict=True))
        lower, upper = self.discrepancy_interval
        if not lower <= ratio <= upper:
            return False
        remainder_power = ratio**self.denominator * prod(u**c for u, c in zip(
            self.fractional_powers, coefficients, strict=True))
        return pow2(self.denominator*grid_numerator) <= remainder_power < pow2(
            self.denominator*(grid_numerator+1))


class ModularMotherChart(ShadowChart):
    """On the all-small trace, use the new decoder at the actual mother interface."""

    def __init__(self, rows, original_basis):
        super().__init__(rows, original_basis)
        self.rebuild()

    def rebuild(self):
        weights = tuple(self.proxies[k] for k in self.learned)
        self.decoder = ModularProjection(weights, self.q, all_small=True)
        limit = self.q*self.type_budget*(1+2*(len(weights)+1)*self.decoder.bound)
        rounded = sign_round((*weights, self.q), limit)
        self.new_weights = tuple(F(a, rounded[-1]) for a in rounded[:-1])
        self.decoded = dict(zip(self.learned, self.new_weights, strict=True))

    def batch(self, rows):
        keys = dict.fromkeys([self.reference_key, *(key for row in rows for key, _ in row.values())])
        for key in keys:
            if key in self.decoded:
                self.counters['cache_hits'] += 1
                continue
            if key not in self.proxies:
                self.proxies[key] = scaled_log(abs(self.raw[key]), self.q)
            target = self.proxies[key]
            cert = self.decoder.small_certificate(target)
            self.counters['mother_decodes'] += 1
            if cert is None:
                assert key not in self.learned
                assert all(abs(target-dot(c, self.decoder.weights)) > 2*self.q
                           for c in product((-1, 0, 1), repeat=len(self.learned)))
                self.learned.append(key)
                self.counters['restarts'] += 1
                self.rebuild()
                self.stored_triangle = None
                raise Restart
            assert target == dot(cert.coefficients, self.decoder.weights)+self.q*cert.residual
            self.decoded[key] = dot(cert.coefficients, self.new_weights)+cert.residual


def check_moduli():
    rng = Random(2708)
    cases = [((0,), 3), ((1,), 4), ((2**120, 3**84, 1), 5),
             ((2**80, 2**81, 1), 5), ((-17, 0, 2, 1), 4)]
    for n in range(1, 5):
        for _ in range(20):
            cases.append((tuple(rng.randrange(-150, 151) for _ in range(n)), rng.randrange(1, 5)))
    checked, nonzero_kernel = 0, 0
    repeated_primes = False
    for a, radius in cases:
        result = separating_modulus(a, radius)
        assert all(dot(a, b) == 0 for b in result.basis)
        assert result.ranks == tuple(sorted(result.ranks, reverse=True))
        assert prod(result.primes) == result.value
        repeated_primes |= len(set(result.primes)) < len(result.primes)
        if result.primes:
            assert result.value <= (max(result.primes)*(1 << (2*len(a)))*radius)**len(a)
        for x in product(range(-radius, radius+1), repeat=len(a)):
            if dot(x, x) <= radius*radius:
                value = dot(a, x)
                assert value == 0 or value % result.value
                nonzero_kernel += bool(any(x) and value == 0)
                checked += 1
    assert repeated_primes and nonzero_kernel
    return {'inputs': len(cases), 'bounded_vectors': checked, 'nonzero_kernel_vectors': nonzero_kernel}


def check_projection():
    count = Counter()
    for weights in ((), (0,), (4, -11), (31, 39, 127), (333, -790, 27)):
        for q in (1, 4, 32):
            engine = ModularProjection(weights, q, all_small=True)
            targets = {dot(weights, c)+e for c in product((-1, 0, 1), repeat=len(weights))
                       for e in range(-3*q, 3*q+1)}
            for target in targets:
                cert = engine.small_certificate(target)
                assert cert is not None and target == dot(weights, cert.coefficients)+q*cert.residual
                count['near_targets'] += 1
            target = engine.modulus*(1+engine.bound*(1+sum(map(abs, weights))))
            assert engine.candidate(target) is not None and engine.small_certificate(target) is None
            count['exact_alias_rejections'] += 1

    # The large all-small branch uses 2^t exactly, including negative exponents.
    wide = ModularProjection((2**800, 3**500, 7), 4)
    for c in product((-1, 0, 1), repeat=3):
        target = dot(c, wide.weights)-11
        decoded, residual = wide.candidate(target)
        assert target == dot(decoded, wide.weights)+residual
        count['wide_targets'] += 1
    assert wide.modulus.bit_length() < max(a.bit_length() for a in wide.weights)//4

    powered = ModularProjection((500_000,), 1, all_small=True)
    assert powered.learned_powers is not None
    for target in (500_003, 499_997, -499_997, -500_003):
        cert = powered.small_certificate(target)
        assert cert is not None and target == dot(powered.weights, cert.coefficients)+cert.residual
        count['powered_small'] += 1
    return dict(count)


def check_peeled_residual():
    # Two scales and a nontrivial shared denominator. One learned item has a
    # negative fractional tail. The parameters are sized for exact examples.
    q, step_factors, scales, bound = 2, (2, 3), (2000, 50), 3
    prefix = (2, 6)
    digit_rows = ((2, 0), (-1, 2), (1, -3))
    tails = (F(1), F(3, 4), F(5, 4))
    grids = (0, -1, 0)
    learned = tuple(pow2(q*dot(row, scales))*a**q for row, a in zip(digit_rows, tails, strict=True))
    scale_powers = tuple(pow2(q*denom*scale) for denom, scale in zip(prefix, scales, strict=True))
    base, cap, tolerance = 40_000, 9, 10
    decoder = PeeledResidual(q, bound, learned, digit_rows, prefix, scale_powers, grids)
    cases = 0
    source = IncrementalPowers(step_factors, scale_powers, cap, tolerance, 40)
    weights = tuple(q*evaluate_digits(row, base)*base+e for row, e in zip(digit_rows, grids, strict=True))
    for digits in product((-1, 0, 1), repeat=2):
        for tail in (F(1), F(3, 4), F(5, 4)):
            target = pow2(q*dot(digits, scales))*tail**q
            peeled = source.decode(target)
            assert peeled.kind == 'success'
            assert peeled == direct_power(target**prefix[-1],
                                          tuple(pow2(q*prefix[-1]*s) for s in scales),
                                          cap, tolerance, pow2(prefix[-1]), 40)
            encoded = q*evaluate_digits(peeled.digits, base)*base+peeled.grid_numerator
            for c in product((-1, 0, 1), repeat=3):
                for e in range(-bound, bound+1):
                    assert decoder.check(target, c, e) == (encoded == dot(c, weights)+e)
                    cases += 1
    return {'exact_peeled_residual_tests': cases}


def check_market():
    quotes = 0
    for case in pooled.checks():
        chart = ModularMotherChart(((1, case['slope_sign']*F(1, 2)),), (0,))
        for event in case['events']:
            if 'returned_price' not in event:
                continue
            price = event['returned_price']
            reply = chart.reply(price)
            check_chart(chart, reply, [pow2(-a) for a in price])
            assert exact_labels(reply[0], reply[2], chart.eps) == event['actual_labels']
            quotes += 1
    assert quotes == 77
    cold_restarts = 0
    gap = 100_000
    for sign in (-1, 1):
        chart = ModularMotherChart(((1, sign*pow2(-gap)),), (0,))
        try:
            chart.reply((0, 0))
        except Restart:
            assert chart.counters['restarts'] == 1
            cold_restarts += 1
        else:
            raise AssertionError('cold quote has an independent minor')
        for price in ((0, 0), (gap, 0)):
            reply = chart.reply(price)
            scales = [pow2(-a) for a in price]
            check_chart(chart, reply, scales)
            exact = scaled_basis(chart.rows, scales, reply[2])
            labels = exact_labels(reply[0], reply[2], chart.eps)
            assert labels == exact_labels(exact, reply[2], chart.eps)
        assert labels == (sign, sign)
    return {'market_quotes': quotes, 'cold_restarts': cold_restarts}


def check_budgets():
    epsilon = F(1, 8)
    reduction = max(2*(5+epsilon)+4, 2*(4+epsilon)+4*(1+epsilon))
    modulus = reduction+4
    assert (reduction, modulus) == (F(57, 4), F(73, 4))
    assert modulus < F(81, 4)
    return {'lattice_reduction': str(reduction), 'separating_modulus': str(modulus),
            'verified_mother_request': 6, 'ordinary_quote': 8}


if __name__ == '__main__':
    print(json.dumps({'moduli': check_moduli(), 'projection': check_projection(),
                      'peeled_residual': check_peeled_residual(), 'market': check_market(),
                      'budgets': check_budgets()}, sort_keys=True))
