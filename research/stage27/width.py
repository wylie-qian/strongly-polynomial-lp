"""Exact checks for the short certificate acceptance rules."""

from fractions import Fraction
from itertools import combinations, product
from math import prod


def power_of_two(exponent):
    if exponent < 0:
        return Fraction(1, 1 << -exponent)
    return Fraction(1 << exponent)


def floor_log_of_power(value):
    estimate = value.numerator.bit_length() - value.denominator.bit_length()
    return estimate - (value < power_of_two(estimate))


def original_signal(digits, scales, terminal_signal):
    return terminal_signal * prod(
        scale**digit for scale, digit in zip(scales, digits, strict=True)
    )


def encoded_target(digits, radix, q, terminal_signal):
    accumulator = 0
    for digit in digits:
        accumulator = radix * accumulator + digit
    return q * radix * accumulator + floor_log_of_power(terminal_signal)


def learn_tail(signal, digits, powers, denominator, grid_integer):
    return (
        signal**denominator
        * prod(power ** (-digit) for power, digit in zip(powers, digits, strict=True))
        * power_of_two(-denominator * grid_integer)
    )


def verify_large(target_signal, signals, tails, coefficients, residual, q, denominator, cap):
    raw = target_signal * prod(
        signal ** (-c) for signal, c in zip(signals, coefficients, strict=True)
    )
    if not power_of_two(-q * cap) <= raw <= power_of_two(q * cap):
        return False
    corrected = raw**denominator * prod(
        tail**c for tail, c in zip(tails, coefficients, strict=True)
    )
    return (
        power_of_two(denominator * residual)
        <= corrected
        < power_of_two(denominator * (residual + 1))
    )


def verify_small(target, weights, coefficients, residual, bound):
    if all(abs(w) < bound for w in weights):
        if abs(target) > (len(weights) + 1) * bound**2:
            return False
        return target == sum(c * w for c, w in zip(coefficients, weights, strict=True)) + residual
    products = prod(
        power_of_two(w)**c for c, w in zip(coefficients, weights, strict=True)
    )
    return power_of_two(target) == power_of_two(residual) * products


def check_large():
    q, denominator, radix, cap = 8, 3, 1024, 4
    lambdas = (1024, 11)
    scales = tuple(power_of_two(q * unit) for unit in lambdas)
    powers = tuple(scale**denominator for scale in scales)
    learned_digits = ((1, 0), (0, 1))
    terminal_signals = (Fraction(3, 2), Fraction(3, 4))
    signals = tuple(
        original_signal(digits, scales, terminal)
        for digits, terminal in zip(learned_digits, terminal_signals, strict=True)
    )
    tails = tuple(
        learn_tail(signal, digits, powers, denominator, floor_log_of_power(terminal))
        for signal, digits, terminal in zip(signals, learned_digits, terminal_signals, strict=True)
    )
    weights = tuple(
        encoded_target(digits, radix, q, terminal)
        for digits, terminal in zip(learned_digits, terminal_signals, strict=True)
    )
    assert tails == tuple(
        (terminal / power_of_two(floor_log_of_power(terminal))) ** denominator
        for terminal in terminal_signals
    )
    cases = (
        ((0, 0), Fraction(1)),
        ((1, 0), Fraction(3, 2)),
        ((0, 1), Fraction(3, 4)),
        ((1, -1), Fraction(7, 8)),
        ((-1, 2), Fraction(1, 4)),
        ((2, 2), Fraction(9, 8)),
        ((-2, -2), Fraction(2)),
        ((0, 2), Fraction(15, 4)),
        ((0, 3), Fraction(1, 2)),
        ((-3, 0), Fraction(1)),
    )
    checked = accepted = endpoint = 0
    for digits, terminal in cases:
        target_signal = original_signal(digits, scales, terminal)
        target = encoded_target(digits, radix, q, terminal)
        for c in product(range(-2, 3), repeat=2):
            for residual in range(-2, 3):
                expected = target == sum(w * v for w, v in zip(weights, c, strict=True)) + residual
                answer = verify_large(target_signal, signals, tails, c, residual, q, denominator, cap)
                assert answer == expected
                checked += 1
                accepted += answer
                endpoint += answer and terminal == 1
    assert accepted and endpoint
    assert verify_large(Fraction(1), signals, tails, (0, 0), 0, q, denominator, cap)
    assert not verify_large(Fraction(1), signals, tails, (0, 0), -1, q, denominator, cap)
    return checked, accepted


def check_small():
    checked = 0
    for weights in ((), (0, 2, -3), (-8, 7), (4,), (-4,)):
        for coefficients in product(range(-2, 3), repeat=len(weights)):
            for residual in (-4, -1, 0, 2, 4):
                exact = sum(w * c for w, c in zip(weights, coefficients, strict=True)) + residual
                for target in (exact - 1, exact, exact + 1, -85, 85):
                    assert verify_small(target, weights, coefficients, residual, 4) == (target == exact)
                    checked += 1
    return checked


def check_new_target_alias():
    weight, bound, modulus = 9, 2, 67
    for dc, dr in product(range(-2 * bound, 2 * bound + 1), repeat=2):
        if (weight * dc + dr) % modulus == 0:
            assert weight * dc + dr == 0
    target = modulus
    assert target % modulus == 0
    assert not verify_small(target, (weight,), (0,), 0, bound)


def forest_normalize(table):
    rows, columns = len(table), len(table[0])
    adjacency = [[] for _ in range(rows + columns)]
    for i, row in enumerate(table):
        for j, entry in enumerate(row):
            if entry:
                adjacency[i].append((rows + j, abs(entry)))
                adjacency[rows + j].append((i, abs(entry)))

    factors = [None] * (rows + columns)
    forest = []
    for root in range(rows + columns):
        if factors[root] is not None:
            continue
        factors[root] = Fraction(1)
        queue = [root]
        for vertex in queue:
            for other, weight in adjacency[vertex]:
                if factors[other] is None:
                    factors[other] = 1 / (factors[vertex] * weight)
                    queue.append(other)
                    forest.append((min(vertex, other), max(vertex, other) - rows))

    normalized = tuple(
        tuple(factors[i] * value * factors[rows + j] for j, value in enumerate(row))
        for i, row in enumerate(table)
    )
    assert all(abs(normalized[i][j]) == 1 for i, j in forest)
    return normalized


def check_forest():
    table = tuple(tuple(Fraction(value) for value in row) for row in (
        (0, -2, 3, 0), (0, 5, 7, 0), (11, 0, 0, 0),
    ))
    baseline = forest_normalize(table)
    checked = 0
    for exponent_vector in product((-23, 0, 31), repeat=4):
        scales = tuple(power_of_two(e) for e in (*exponent_vector, -11, 9, -37))
        transformed = tuple(
            tuple(entry * scales[len(table) + j] / scales[i] for j, entry in enumerate(row))
            for i, row in enumerate(table)
        )
        assert forest_normalize(transformed) == baseline
        checked += 1
    return checked


def check_weak_order():
    def table(exponents):
        a, b, c, d = tuple(power_of_two(e) for e in exponents)
        return ((1, 0), (0, 1), (a, c), (b, -d))

    def minor_type(columns):
        values = tuple(a * d - b * c for ((a, b), (c, d)) in combinations(columns, 2))
        return tuple(x > 0 for x in values), tuple(abs(a) < abs(b) for a, b in product(values, repeat=2))

    def cross_ratio(columns):
        (_, _, (a, c), (b, d)) = columns
        return abs(a * d / (b * c))

    first, second = table((-10, -11, -13, -15)), table((-10, -12, -13, -14))
    assert minor_type(first) == minor_type(second)
    assert cross_ratio(first) == Fraction(1, 2)
    assert cross_ratio(second) == 2


def check_exact_cover_paths():
    universe = frozenset(range(4))
    sets = ({0, 1}, {2, 3}, {0, 2}, {1, 3}, {0, 1, 2, 3}, {0})
    primes = (2, 3, 5, 7)
    weights = tuple(prod(primes[i] for i in subset) for subset in sets)
    threshold = prod(primes)
    checked = covers = 0
    for decisions in product((False, True), repeat=len(sets)):
        value = 1
        slacks = []
        for use_upper_end, weight in zip(decisions, weights, strict=True):
            following = value * weight if use_upper_end else value
            slacks.extend((following - value, weight * value - following))
            value = following
        assert all(x >= 0 for x in slacks)
        assert sum(x > 0 for x in slacks) == len(sets)
        selected = [subset for subset, pick in zip(sets, decisions, strict=True) if pick]
        exact = frozenset().union(*selected) == universe and sum(map(len, selected)) == len(universe)
        assert (value == threshold) == exact
        covers += exact
        checked += 1
    assert covers == 3
    return checked, covers


if __name__ == "__main__":
    large, accepted = check_large()
    small = check_small()
    check_new_target_alias()
    print(f"Large-log certificates: {large}, accepted: {accepted}")
    print(f"Small-log certificates: {small}")
    print("A new target can alias zero under a modulus with a saturated short kernel.")
    print(f"Canonical tables under exact positive column scaling: {check_forest()}")
    check_weak_order()
    print("Two real four-column matrices have the same minor signs and order, with distinct cycle sums.")
    paths, covers = check_exact_cover_paths()
    print(f"Exact-cover circuit ratios: {paths}, exact covers: {covers}")
