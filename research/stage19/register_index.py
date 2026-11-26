"""Exact scalar-register version of the fixed-dimensional history kernels.

The implementation deliberately denies hash, int, floor, numerator/denominator,
bit_length, and bitwise access to a Scalar.  Ring operations and comparisons
are the only operations available to the algorithm.  Fraction is used behind
that interface as a testing interpreter, not as a unit-time Python claim.

Geometry, moments, affine lazy updates, and B+ separator comparisons use this
interface.  The Stage17 index's combinatorial traversal is reused.  Constant
Faulhaber coefficients and all indices are ordinary small control data.
This is a kernel implementation and exact cross-check, not a complete LP solver.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
import json
from math import comb
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage17.check_history_index import (  # noqa: E402
    Block, DIRECTIONS, HistoryIndex, total,
)


class Scalar:
    """An opaque exact register; only the independent test harness can inspect."""

    __slots__ = ("__value",)
    operations = Counter()
    forbidden_attempts = Counter()

    def __init__(self, value):
        if isinstance(value, Scalar):
            self.__value = value.__value
        else:
            self.__value = Fraction(value)

    @staticmethod
    def _coerce(value):
        if isinstance(value, Scalar):
            return value.__value
        if isinstance(value, (int, Fraction)):
            return Fraction(value)
        raise TypeError("only scalar registers or explicit rational constants")

    def __add__(self, other):
        Scalar.operations["add"] += 1
        return Scalar(self.__value + self._coerce(other))

    __radd__ = __add__

    def __sub__(self, other):
        Scalar.operations["subtract"] += 1
        return Scalar(self.__value - self._coerce(other))

    def __rsub__(self, other):
        Scalar.operations["subtract"] += 1
        return Scalar(self._coerce(other) - self.__value)

    def __neg__(self):
        Scalar.operations["negate"] += 1
        return Scalar(-self.__value)

    def __mul__(self, other):
        Scalar.operations["multiply"] += 1
        return Scalar(self.__value * self._coerce(other))

    __rmul__ = __mul__

    def __eq__(self, other):
        Scalar.operations["compare"] += 1
        return self.__value == self._coerce(other)

    def __lt__(self, other):
        Scalar.operations["compare"] += 1
        return self.__value < self._coerce(other)

    def __le__(self, other):
        Scalar.operations["compare"] += 1
        return self.__value <= self._coerce(other)

    def __gt__(self, other):
        Scalar.operations["compare"] += 1
        return self.__value > self._coerce(other)

    def __ge__(self, other):
        Scalar.operations["compare"] += 1
        return self.__value >= self._coerce(other)

    def __bool__(self):
        return self != 0

    def __pow__(self, exponent):
        # The exponent is control data, not a value extracted from a register.
        if not isinstance(exponent, int) or exponent < 0:
            raise TypeError("nonnegative explicit exponent required")
        result, base = Scalar(1), self
        while exponent:
            if exponent % 2:
                result = result * base
            exponent //= 2
            if exponent:
                base = base * base
        return result

    def _forbidden(self, name):
        Scalar.forbidden_attempts[name] += 1
        raise TypeError("register digit access is forbidden: " + name)

    def __hash__(self):
        return self._forbidden("hash")

    def __int__(self):
        return self._forbidden("int")

    def __index__(self):
        return self._forbidden("index")

    def __floordiv__(self, other):
        return self._forbidden("floor division")

    def __truediv__(self, other):
        return self._forbidden("division")

    def bit_length(self):
        return self._forbidden("bit_length")

    @property
    def numerator(self):
        return self._forbidden("numerator")

    @property
    def denominator(self):
        return self._forbidden("denominator")


def reveal_for_test(value):
    """Test-harness operation, never used by an algorithmic kernel."""
    return value._Scalar__value if isinstance(value, Scalar) else Fraction(value)


class RegisterDirectionTree:
    """B+ tree with scalar ordered keys; no hash table of wide integers."""

    def __init__(self):
        # None is a structural minus-infinity sentinel, not a numeric float.
        self.root = Block(None, 0)

    def insert(self, key):
        starts = []
        next_start = key + 1

        def split(block):
            if not block.children:
                if block.low is not None and block.low == next_start:
                    return None
                starts.append((0, key))
                return Block(next_start, 0)
            index = 0
            for j, child in enumerate(block.children):
                if child.low is None or child.low <= next_start:
                    index = j
                else:
                    break
            right = split(block.children[index])
            if right is None:
                return None
            block.children.insert(index + 1, right)
            if len(block.children) <= 3:
                return None
            upper = block.children[2:]
            block.children = block.children[:2]
            starts.append((block.level, upper[0].low - 1))
            return Block(upper[0].low, block.level, upper)

        old = self.root
        other = split(old)
        if other is not None:
            self.root = Block(old.low, old.level + 1, [old, other])
        return starts


@lru_cache(maxsize=None)
def power_sum_constants(degree):
    """Fixed small rational coefficients, independent of every register value."""
    coefficients = [Fraction(0)] + [Fraction(comb(degree + 1, j))
                                   for j in range(1, degree + 2)]
    for lower in range(degree):
        factor = comb(degree + 1, lower)
        for j, coefficient in enumerate(power_sum_constants(lower)):
            coefficients[j] -= factor * coefficient
    return tuple(coefficient / (degree + 1) for coefficient in coefficients)


def translated_sum(degree, offset):
    coefficients = power_sum_constants(degree)
    return tuple(sum((offset ** (k - j)) * (coefficients[k] * comb(k, j))
                     for k in range(j, len(coefficients)))
                 for j in range(len(coefficients)))


def tighten(zone, i, j, bound):
    if zone[i][j] <= bound:
        return zone
    if zone[j][i] + bound < 0:
        return None
    return tuple(tuple(min(old, row[i] + bound + via)
                       for old, via in zip(row, zone[j])) for row in zone)


def fibers(zone):
    """Disjoint fibers selected using only integer-difference comparisons."""
    dimension = len(zone) - 1
    base = tuple(row[:dimension] for row in zone[:dimension])
    for lower in range(dimension):
        lower_part = base
        for i in range(dimension):
            bound = zone[i][dimension] - zone[lower][dimension] - int(i < lower)
            lower_part = tighten(lower_part, i, lower, bound)
            if lower_part is None:
                break
        if lower_part is None:
            continue
        for upper in range(dimension):
            part = lower_part
            for i in range(dimension):
                bound = zone[dimension][i] - zone[dimension][upper] - int(i < upper)
                part = tighten(part, upper, i, bound)
                if part is None:
                    break
            if part is not None:
                # Projection of a closed DBM already enforces lower <= upper.
                yield lower, upper, part


def integrate(zone, polynomial):
    dimension = len(zone) - 1
    if dimension == 0:
        return polynomial.get((), Scalar(0))
    if dimension == 1:
        low_minus_one, high = -zone[0][1] - 1, zone[1][0]
        return sum(weight * (translated_sum(powers[0], high)[0]
                             - translated_sum(powers[0], low_minus_one)[0])
                   for powers, weight in polynomial.items())
    result = Scalar(0)
    for lower, upper, base in fibers(zone):
        projected = {}
        for powers, weight in polynomial.items():
            endpoints = ((upper, zone[dimension][upper], weight),
                         (lower, -zone[lower][dimension] - 1, -weight))
            for variable, offset, coefficient in endpoints:
                coefficients = translated_sum(powers[-1], offset)
                if variable == 0:
                    coefficients = coefficients[:1]
                for order, value in enumerate(coefficients):
                    if value:
                        term = list(powers[:-1])
                        if variable:
                            term[variable - 1] += order
                        monomial = tuple(term)
                        projected[monomial] = (projected.get(monomial, Scalar(0))
                                               + coefficient * value)
        projected = {powers: value for powers, value in projected.items() if value}
        if projected:
            result += integrate(base, projected)
    return result


def register_moments(bounds, radius, pivot):
    if pivot:
        to_y = [radius + min(row) for row in bounds]
        from_y = [radius + min(column) for column in zip(*bounds)]
        bounds = tuple((*row, value) for row, value in zip(bounds, to_y)) + ((*from_y, 0),)
    result = []
    for index in range(5):
        powers = [0] * (len(bounds) - 1)
        if index:
            powers[index - 1] = 1
        result.append(integrate(bounds, {tuple(powers): Scalar(1)}))
    return tuple(result)


class RegisterHistoryIndex(HistoryIndex):
    def __init__(self, radius, pivot):
        super().__init__(Scalar(radius), pivot, register_moments)
        self.directions = {direction: RegisterDirectionTree() for direction in DIRECTIONS}


def serialize_nonnegative(value, width):
    """Export an integral register in [0,2**width), MSB first.

    Contract: integrality is an invariant supplied by the calling algorithm.
    No arbitrary real floor oracle is used or claimed.  Output costs width
    scalar comparisons and at most width subtractions; loop control costs
    O(width log(width+2)) bit operations.  Build the threshold by doubling.
    """
    if not isinstance(width, int) or width < 0:
        raise ValueError("nonnegative explicit width required")
    threshold = Scalar(1)
    for _ in range(width):
        threshold = threshold + threshold
    if value < 0 or not value < threshold:
        raise ValueError("register outside declared range")
    bits = []
    remainder = Scalar(value)
    for _ in range(width):
        threshold = threshold * Fraction(1, 2)
        bit = remainder >= threshold
        bits.append(bit)
        if bit:
            remainder = remainder - threshold
    if remainder != 0:
        raise ValueError("input violated the integral-register contract")
    return bits


def serialize_signed(value, magnitude_width):
    negative = value < 0
    return negative, serialize_nonnegative(-value if negative else value, magnitude_width)


def decoded_for_test(signed_bits):
    negative, bits = signed_bits
    result = 0
    for bit in bits:
        result = 2 * result + int(bit)
    return -result if negative else result


def check_small(pivot, seed):
    rng = Random(seed)
    radius = 1
    index = RegisterHistoryIndex(radius, pivot)
    limit = 2 * radius if pivot else radius
    points = [(0, *x) for x in product(range(-limit, limit + 1), repeat=4)]
    multiplicity = {x: 2 * radius + 1 - max(x) + min(x) if pivot else 1 for x in points}
    wealth = {x: Fraction(1) for x in points if multiplicity[x] > 0}
    queries = prices = updates = 0
    schedule = [(i, j, bound) for i, j in DIRECTIONS for bound in (-1, 0)]
    schedule.extend((1, 2, bound) for bound in (-2, 1))
    rng.shuffle(schedule)
    for step, cut in enumerate(schedule):
        i, j, bound = cut
        scalar_cut = (i, j, Scalar(bound))
        index.insert(scalar_cut)
        # Duplicate insertion must not create a cell or hash the register.
        index.insert(scalar_cut)
        if step % 3 == 0:
            cuts = [scalar_cut]
            a, b = Fraction(3, 2), Fraction(1, 8)
            index.update_range(cuts, (Scalar(a), Scalar(b)))
            for x in wealth:
                if x[i] - x[j] <= bound:
                    wealth[x] = a * wealth[x] + b
            updates += 1
        chosen = [scalar_cut, (j, i, Scalar(-bound))]
        expected = total(tuple(multiplicity[x] * wealth[x] * t for t in (1, *x[1:]))
                         for x in wealth if x[i] - x[j] == bound)
        actual = index.range_sum(chosen)
        assert tuple(map(reveal_for_test, actual)) == expected
        queries += 1
        if step % 5 == 0:
            price = [0] + [rng.randrange(-1, 2) for _ in range(4)]
            expected_winners, expected_score = [Fraction(0)] * 5, Fraction(0)
            for x, weight in wealth.items():
                values = [u - p for u, p in zip(x, price)]
                maximum = max(values)
                mass = multiplicity[x] * weight
                expected_winners[values.index(maximum)] += mass
                expected_score += maximum * mass
            score, winners = index.price_score(list(map(Scalar, price)))
            assert reveal_for_test(score) == expected_score
            assert list(map(reveal_for_test, winners)) == expected_winners
            prices += 1
    assert index.stats["B+ promotions"] > 0
    return {"pivot": pivot, "points": len(wealth), "range_checks": queries,
            "price_checks": prices, "affine_updates": updates, "stats": dict(index.stats)}


def check_large(radius, pivot):
    before = Scalar.operations.copy()
    index = RegisterHistoryIndex(radius, pivot)
    degree = 5 if pivot else 4
    count = (2 * radius + 1) ** degree
    assert reveal_for_test(index.root.mass[0]) == count
    equality = [(1, 0, Scalar(0)), (0, 1, Scalar(0))]
    result = index.range_sum(equality)
    assert tuple(map(reveal_for_test, result)) == ((2 * radius + 1) ** (degree - 1), 0, 0, 0, 0)
    index.update_range(equality, (Scalar(Fraction(3, 2)), Scalar(Fraction(1, 8))))
    assert reveal_for_test(index.root.mass[0]) == count + Fraction(5, 8) * (2 * radius + 1) ** (degree - 1)
    price = list(map(Scalar, (0, 0, 0, 0, 0)))
    score, winners = index.price_score(price)
    assert sum(map(reveal_for_test, winners)) == reveal_for_test(index.root.mass[0])
    # Independent closed formula for maximum of uniform integer coordinates.
    def sums(high, power):
        coefficients = power_sum_constants(power)
        return sum(value * high ** i for i, value in enumerate(coefficients))
    def maximum(d):
        answer = radius * (2 * radius + 1) ** d - sums(2 * radius, d)
        return answer if pivot else answer + sums(radius, d)
    assert reveal_for_test(score) == maximum(degree) + Fraction(5, 8) * maximum(degree - 1)
    return {"radius_bits": radius.bit_length(), "pivot": pivot,
            "register_operations": dict(Scalar.operations - before), "closed_formula_checks": 5}


def check_ordered_keys():
    rng = Random(1942)
    keys = [(2**1024 + 19) * value for value in range(-20, 21)]
    rng.shuffle(keys)
    tree = RegisterDirectionTree()
    promotions = 0
    for key in keys:
        promotions += sum(level > 0 for level, _ in tree.insert(Scalar(key)))
        assert not tree.insert(Scalar(key))
    leaves = []

    def visit(block, root=False):
        if not block.children:
            assert block.level == 0
            leaves.append(None if block.low is None else reveal_for_test(block.low))
            return
        assert 2 <= len(block.children) <= 3
        for child in block.children:
            assert child.level == block.level - 1
            visit(child)

    visit(tree.root, True)
    assert leaves == [None] + sorted(value + 1 for value in keys)
    assert promotions > 0
    return {"distinct_keys": len(keys), "duplicate_keys_checked": len(keys),
            "key_bits_at_least": 1024, "height": tree.root.level,
            "promotions": promotions, "order_verified": True}


def run():
    Scalar.operations.clear()
    Scalar.forbidden_attempts.clear()
    small = [check_small(pivot, 1900 + int(pivot)) for pivot in (False, True)]
    ordered_keys = check_ordered_keys()
    large = [check_large(radius, pivot) for pivot in (False, True)
             for radius in (10**12 + 7, 2**256 + 7)]
    # Same branch shapes require no digit-dependent geometry operation count.
    assert large[0]["register_operations"] == large[1]["register_operations"]
    assert large[2]["register_operations"] == large[3]["register_operations"]
    serialization = 0
    for width in range(0, 10):
        for value in range(-(2**width - 1), 2**width):
            assert decoded_for_test(serialize_signed(Scalar(value), width)) == value
            serialization += 1
    for width in (64, 257, 1024):
        for value in (0, 1, 2**width - 1, -(2**width - 1), 2**(width - 1) + 17):
            assert decoded_for_test(serialize_signed(Scalar(value), width)) == value
            serialization += 1
    assert not Scalar.forbidden_attempts
    return {
        "scope": "opaque scalar geometry/index kernels and bounded-integer serialization; not full LP runtime",
        "same_sign_integral_prices_required": True,
        "no_scalar_digits_or_hashes_accessed": True,
        "small_histories": small,
        "ordered_scalar_keys": ordered_keys,
        "large_radius": large,
        "serialization_cases": serialization,
        "operations": dict(Scalar.operations),
        "forbidden_attempts": dict(Scalar.forbidden_attempts),
        "comparison_implementation": "Stage17 traversal reused; lattice fiber integration adapted without scalar memoization or numerator extraction",
    }


if __name__ == "__main__":
    result = run()
    output = Path(__file__).with_name("register_checks.json")
    output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result, indent=2, sort_keys=True))
