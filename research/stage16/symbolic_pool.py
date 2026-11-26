"""Count anchored demand versions and sum their utility without a loop over R.

Each coordinate other than the anchor is absent or has an integral demand
difference in [1-R, R-1]. A history item is (price, labels), where prices are
integral and labels are +1 or -1. The procedure is polynomial in the history
length and the input bit length for each fixed number of coordinates.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb


def _box(size, bound):
    # zone[i][j] is the closed upper bound on x_i - x_j, with x_0 fixed at 0.
    radii = (0,) + (bound,) * (size - 1)
    return tuple(tuple(0 if i == j else radii[i] + radii[j] for j in range(size))
                 for i in range(size))


def _tighten(zone, i, j, bound):
    """Insert one directed difference constraint into a closed integer zone."""
    if zone[i][j] <= bound:
        return zone
    if zone[j][i] + bound < 0:
        return None
    return tuple(tuple(min(old, row[i] + bound + via)
                       for old, via in zip(row, zone[j])) for row in zone)


def _winner_zones(zone, signed_price, good):
    """Split by a unique winning index. Bad indices win every cross-label tie."""
    for j, allowed in enumerate(good):
        if allowed:
            part = zone
            for i in range(len(zone)):
                if i == j:
                    continue
                strict = not good[i] or i < j
                bound = signed_price[i] - signed_price[j] - int(strict)
                part = _tighten(part, i, j, bound)
                if part is None:
                    break
            if part is not None:
                yield j, part


@lru_cache(maxsize=8192)
def _fibers(zone):
    """Partition the projection by the first active lower and upper bounds."""
    r = len(zone) - 1
    base = tuple(row[:r] for row in zone[:r])
    parts = []
    for lower in range(r):
        lower_part = base
        for i in range(r):
            bound = zone[i][r] - zone[lower][r] - int(i < lower)
            lower_part = _tighten(lower_part, i, lower, bound)
            if lower_part is None:
                break
        if lower_part is None:
            continue
        for upper in range(r):
            part = lower_part
            for i in range(r):
                bound = zone[r][i] - zone[r][upper] - int(i < upper)
                part = _tighten(part, upper, i, bound)
                if part is None:
                    break
            if part is not None:
                # On this part, x_lower - zone[lower][r] <= x_r
                #                                      <= x_upper + zone[r][upper].
                parts.append((lower, upper, part))
    return tuple(parts)


@lru_cache(maxsize=None)
def _power_sum(degree):
    """Coefficients of F satisfying F(0)=0, F(z)-F(z-1)=z**degree."""
    numerator = [Fraction(0)] + [Fraction(comb(degree + 1, k))
                                  for k in range(1, degree + 2)]
    for j in range(degree):
        factor = comb(degree + 1, j)
        for k, coeff in enumerate(_power_sum(j)):
            numerator[k] -= factor * coeff
    return tuple(coeff / (degree + 1) for coeff in numerator)


@lru_cache(maxsize=8192)
def _translated_sum(degree, offset):
    """Expand F_degree(x + offset) in powers of x."""
    coeffs = _power_sum(degree)
    return tuple(sum(coeffs[k] * comb(k, j) * offset ** (k - j)
                     for k in range(j, len(coeffs))) for j in range(len(coeffs)))


def _integrate(zone, polynomial):
    """Sum a sparse rational polynomial over the integer points of a zone."""
    r = len(zone) - 1
    if r == 0:
        return polynomial.get((), 0)
    if r == 1:
        low_minus_one, high = -zone[0][1] - 1, zone[1][0]
        return sum(weight * (_translated_sum(powers[0], high)[0]
                             - _translated_sum(powers[0], low_minus_one)[0])
                   for powers, weight in polynomial.items())

    result = 0
    for lower, upper, base in _fibers(zone):
        projected = {}
        for powers, weight in polynomial.items():
            degree = powers[-1]
            endpoints = ((upper, zone[r][upper], weight),
                         (lower, -zone[lower][r] - 1, -weight))
            for variable, offset, coefficient in endpoints:
                coeffs = _translated_sum(degree, offset)
                # Variable 0 is the anchor, so its positive powers vanish.
                if variable == 0:
                    coeffs = coeffs[:1]
                for order, coeff in enumerate(coeffs):
                    if coeff:
                        term = list(powers[:-1])
                        if variable:
                            term[variable - 1] += order
                        monomial = tuple(term)
                        projected[monomial] = projected.get(monomial, 0) + coefficient * coeff
        projected = {powers: coeff for powers, coeff in projected.items() if coeff}
        if projected:
            result += _integrate(base, projected)
    return result


@lru_cache(maxsize=8192)
def _moment(zone, index):
    """Integral count for index 0, and integral sum of x_index otherwise."""
    powers = [0] * (len(zone) - 1)
    if index:
        powers[index - 1] = 1
    value = Fraction(_integrate(zone, {tuple(powers): 1}))
    if value.denominator != 1:
        raise ArithmeticError("a lattice moment was not integral")
    return value.numerator


def _prices(values, dimension):
    values = tuple(values)
    if len(values) != dimension or not all(isinstance(x, int) for x in values):
        raise ValueError("expected one integral price per coordinate")
    return values


class SymbolicPool:
    """Store disjoint history cells once and evaluate any integral trial price."""

    def __init__(self, radius, side, target, dimension, history=()):
        if not isinstance(radius, int) or radius < 1 or side not in (-1, 1):
            raise ValueError("expected an integer radius >= 1 and side +1 or -1")
        if not isinstance(dimension, int) or not 0 <= target < dimension:
            raise ValueError("invalid dimension or anchor")
        self.dimension = dimension
        self.side = side
        transcript = []
        for prices, labels in history:
            prices, labels = _prices(prices, dimension), tuple(labels)
            if len(labels) != dimension or not all(x in (-1, 1) for x in labels):
                raise ValueError("expected one signed label per coordinate")
            transcript.append((prices, labels))
        others = tuple(i for i in range(dimension) if i != target)
        self.cells = []
        for width in range(len(others) + 1):
            for optional in combinations(others, width):
                support = (target, *optional)
                cells = [_box(len(support), radius - 1)]
                for prices, labels in transcript:
                    good = tuple(labels[i] == side for i in support)
                    if all(good):
                        continue
                    if not any(good):
                        cells = []
                        break
                    signed = tuple(side * prices[i] for i in support)
                    cells = [part for zone in cells
                             for _, part in _winner_zones(zone, signed, good)]
                    if not cells:
                        break
                self.cells.extend((support, zone) for zone in cells)
        self.count = sum(_moment(zone, 0) for _, zone in self.cells)

    def evaluate(self, price):
        """Return (surviving versions, sum of maximum utilities) exactly."""
        price = _prices(price, self.dimension)
        utility = 0
        for support, zone in self.cells:
            signed = tuple(self.side * price[i] for i in support)
            for winner, part in _winner_zones(zone, signed, (True,) * len(support)):
                count = _moment(part, 0)
                demand_sum = _moment(part, winner) if winner else 0
                utility += demand_sum - signed[winner] * count
        return self.count, utility


def evaluate_pool(radius, side, target, history, price):
    """Convenience interface for evaluating one history and one integral price."""
    price = tuple(price)
    pool = SymbolicPool(radius, side, target, len(price), history)
    return pool.evaluate(price)
