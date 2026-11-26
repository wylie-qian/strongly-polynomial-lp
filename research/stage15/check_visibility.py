"""Exact finite checks for the two dyadic constructions in soft-visibility.md."""

from fractions import Fraction
from itertools import combinations, product
from math import isqrt
from random import Random


def power_of_two(exponent):
    if exponent >= 0:
        return 1 << exponent
    return Fraction(1, 1 << -exponent)


def compress_exponents(exponents, coefficient_bound):
    """Anchor zero and truncate large gaps between consecutive exponents."""
    levels = sorted(set(exponents) | {0})
    gap_limit = 1 + (2 * coefficient_bound - 1).bit_length()
    mapped = {levels[0]: 0}
    for lower, upper in zip(levels, levels[1:]):
        mapped[upper] = mapped[lower] + min(upper - lower, gap_limit)
    zero = mapped[0]
    return tuple(mapped[exponent] - zero for exponent in exponents)


def integer_weights(exponents):
    """Multiplying an entire signed sum by a common power preserves its sign."""
    lowest = min(exponents)
    return tuple(1 << (exponent - lowest) for exponent in exponents)


def dot(left, right):
    return sum(x * y for x, y in zip(left, right))


def sign(value):
    return (value > 0) - (value < 0)


def check_gap_compression():
    levels = (-39, -30, -16, -14, -2, 0, 1, 4, 17, 18, 37)
    checked = 0
    for size in (2, 3, 4):
        coefficients = list(product(range(-2, 3), repeat=size))
        for bound in (2, 5, 9):
            allowed = [c for c in coefficients if sum(map(abs, c)) <= bound]
            for exponents in combinations(levels, size):
                mapped = compress_exponents(exponents, bound)
                before, after = integer_weights(exponents), integer_weights(mapped)
                for c in allowed:
                    assert sign(dot(c, before)) == sign(dot(c, after))
                checked += len(allowed)

    # Both highest clusters cancel exactly. Vary the surviving lowest term.
    exponents = (-35, 10, 11, 100, 101)
    for lower_coefficient in (-1, 0, 1):
        c = (lower_coefficient, 2, -1, 2, -1)
        mapped = compress_exponents(exponents, sum(map(abs, c)))
        assert sign(dot(c, integer_weights(exponents))) == lower_coefficient
        assert sign(dot(c, integer_weights(mapped))) == lower_coefficient
    return checked


def exact_sqrt(value):
    if isinstance(value, int):
        result = isqrt(value)
    else:
        result = Fraction(isqrt(value.numerator), isqrt(value.denominator))
    assert result * result == value
    return result


def cap_exponent(candidates, coordinate, floor_exp, bound_exp, exact_dyadics):
    """Search exponents by threshold feasibility on the finite candidate set."""
    maximum = max(row[coordinate] for row in candidates)
    assert maximum <= power_of_two(bound_exp)
    low, high = floor_exp, bound_exp + 1
    if maximum >= power_of_two(low):
        while high - low > 1:
            middle = (low + high) // 2
            if maximum >= power_of_two(middle):
                low = middle
            else:
                high = middle
        if not exact_dyadics or maximum != power_of_two(low):
            low += 1
    target = max(maximum, power_of_two(floor_exp))
    assert target <= power_of_two(low) <= 2 * target
    return low


def weighted_candidates(candidates, exponents):
    weights = integer_weights(exponents)
    rows = [tuple(x * w for x, w in zip(candidate, weights)) for candidate in candidates]
    return [(row, sum(row)) for row in rows]


def survivors(rows, bad_coordinates, bound):
    return [k for k, (row, total) in enumerate(rows)
            if bound * sum(row[j] for j in bad_coordinates) <= total]


def check_family(positive, negative, bound_exp, exact_dyadics=True):
    n = len(positive[0])
    assert all(len(row) == n and row[0] == 1 for row in positive + negative)
    floor_exp = -bound_exp - 4 - 2 * (n - 1).bit_length()
    upper = [cap_exponent(positive, j, floor_exp, bound_exp, exact_dyadics) for j in range(n)]
    lower = [cap_exponent(negative, j, floor_exp, bound_exp, exact_dyadics) for j in range(n)]
    # The floor of an integer half is a nearest integer, including negative ties.
    price = [(u - v) // 2 for u, v in zip(upper, lower)]
    positive_rows = weighted_candidates(positive, [-p for p in price])
    negative_rows = weighted_candidates(negative, price)

    overlap = [[sum(exact_sqrt(x * y) for x, y in zip(b, c)) for c in negative]
               for b in positive]
    old = max(max(row) for row in overlap)
    nonempty = 0
    largest_ratio = Fraction(0)
    for labels in product((-1, 1), repeat=n):
        bad_positive = [j for j, label in enumerate(labels) if label == -1]
        bad_negative = [j for j, label in enumerate(labels) if label == 1]
        keep_positive = survivors(positive_rows, bad_positive, 1024 * n * n)
        keep_negative = survivors(negative_rows, bad_negative, 1024 * n * n)
        if keep_positive and keep_negative:
            new = max(overlap[b][c] for b in keep_positive for c in keep_negative)
            # The exact squared version of J_new <= (5 sqrt(2) / 32) J_old.
            assert 1024 * new * new <= 50 * old * old
            assert 4 * new < old
            largest_ratio = max(largest_ratio, Fraction(new, old))
            nonempty += 1
    return 2 ** n, nonempty, largest_ratio


def check_candidate_contraction():
    rng = Random(270110)
    values = [0] + [4 ** k for k in range(12)]
    checked, nonempty, largest = 0, 0, Fraction(0)
    for n in range(2, 8):
        for _ in range(20):
            families = [[(1,) + tuple(rng.choice(values) for _ in range(n - 1))
                         for _ in range(10)] for _ in range(2)]
            positive, negative = families
            positive.append((1, 4 ** 11) + (0,) * (n - 2))
            if n > 2:
                negative.append((1, 0, 4 ** 11) + (0,) * (n - 3))
            count, valid, ratio = check_family(positive, negative, 22)
            checked += count
            nonempty += valid
            largest = max(largest, ratio)

    # Non-dyadic maxima, below-cutoff nonzero weights, exclusive coordinates,
    # and conservative twofold upper rounding even at an exact power of two.
    tiny = Fraction(1, 1 << 60)
    positive = [(1, 3 ** 2, 0, tiny, 5 ** 2), (1, 1537 ** 2, 0, 0, 0),
                (1, 0, 1000 ** 2, 0, 0)]
    negative = [(1, 0, 11 ** 2, tiny, 0), (1, 0, 1321 ** 2, 0, 0),
                (1, 1100 ** 2, 0, 0, 0)]
    extra, extra_nonempty, _ = check_family(positive, negative, 22, exact_dyadics=False)
    assert extra_nonempty > 0
    return checked, nonempty, largest, extra, extra_nonempty


if __name__ == "__main__":
    forms = check_gap_compression()
    count, valid, ratio, extra, extra_valid = check_candidate_contraction()
    print(f"Dyadic compression: {forms} signed forms and 3 explicit cancellation cases passed.")
    print(f"Coordinate caps: {count} family/reply pairs; {valid} retained both sides; "
          f"largest overlap ratio {ratio}.")
    print(f"Rounding/cutoff cases: {extra} replies; {extra_valid} retained both sides.")
