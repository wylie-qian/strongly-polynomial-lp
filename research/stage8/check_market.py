"""Exact checks for first-event descent in the manuscript's four-slot market.

Run: python3 research/stage8/check_market.py
Only integer arithmetic is used for decisions. All returned gains are scaled
by a positive constant (the common wealth and coordinate multiplicity).
"""
from fractions import Fraction
from itertools import product
import json

C = Fraction(1, 2**14)
ETA = Fraction(1, 16)
LAMBDA = (1 - C) * ETA
DEN = LAMBDA.denominator
NUM = LAMBDA.numerator


def depth(n):
    d = 1
    while 5**d <= 2 * n * 4**d:
        d += 2
    return d


def direction_and_cap(plus, minus, price_twice):
    """Worst signed payoff before applying the outside option; integer cap on tau."""
    up = None if plus is None else 2 * plus - price_twice
    down = None if minus is None else 2 * minus + price_twice
    if down is None or (up is not None and up > down):
        return 1, (up - 1) // 2
    return -1, down // 2


def compressed_gain(radius, price_twice, n=1):
    """Count by the largest four-slot bid of each sign, then sum over thresholds."""
    length = 2 * radius + 1
    pivot_copies = 2 * n * (depth(n) - 1)
    # Price samples here are nonnegative and at most 2R. Outside ties can
    # shift the integer cap down one, hence the one-cell margin.
    weights = {
        k: int(k >= 0) + pivot_copies * max(0, min(length, k + radius + 1))
        for k in range(-3 * radius - 2, 3 * radius + 2)
    }
    total = 0
    for i in range(length + 1):
        plus = i - radius - 1 if i else None
        for j in range(length + 1):
            if not (i or j):
                continue
            minus = j - radius - 1 if j else None
            # Joint CDF = (i+j)^4, with i=0 or j=0 allowing an absent sign.
            size = i + j
            if i and j:
                mass = 12 * (size - 1)**2 + 2
            else:
                mass = size**4 - (size - 1)**4
            now, cap = direction_and_cap(plus, minus, price_twice)
            old, old_cap = direction_and_cap(plus, minus, 0)
            total += mass * now * (
                DEN * weights[cap] + NUM * old * weights[min(cap, old_cap)])
    return total


def diagonal_gain(radius, price_twice):
    """Exact O(R) sum for N=1, collecting pairs with the same bid difference."""
    length = 2 * radius + 1
    pivot_copies = 2 * (depth(1) - 1)

    def threshold_count(cap):
        return int(cap >= 0) + pivot_copies * max(0, min(length, cap + radius + 1))

    total = 0
    # Four identical relative signs: one maximum is absent.
    for size in range(1, length + 1):
        bid = size - radius - 1
        mass = size**4 - (size - 1)**4
        for plus, minus in ((bid, None), (None, bid)):
            now, cap = direction_and_cap(plus, minus, price_twice)
            old, old_cap = direction_and_cap(plus, minus, 0)
            total += mass * now * (
                DEN * threshold_count(cap) + NUM * old * threshold_count(min(cap, old_cap)))

    for delta in range(1 - length, length):
        # i=j+delta. Moving j raises both bids by one, preserving both
        # winning signs and raising both threshold caps by one.
        lo, hi = max(1, 1 - delta), min(length, length - delta)
        plus_at_zero, minus_at_zero = delta - radius - 1, -radius - 1
        now, cap_offset = direction_and_cap(plus_at_zero, minus_at_zero, price_twice)
        old, old_offset = direction_and_cap(plus_at_zero, minus_at_zero, 0)
        joint_offset = min(cap_offset, old_offset)
        # mass(j) = 48j^2 + linear*j + constant.
        linear = 48 * (delta - 1)
        constant = 12 * (delta - 1)**2 + 2

        def prefix(z):
            """Sums of mass(j) and j*mass(j) for 1 <= j <= z."""
            first = z * (z + 1) // 2
            second = first * (2 * z + 1) // 3
            third = first**2
            return (48 * second + linear * first + constant * z,
                    48 * third + linear * second + constant * first)

        mass_to_hi, moment_to_hi = prefix(hi)

        def suffix(j):
            """Both moments over the suffix j..hi of the current diagonal."""
            if j > hi:
                return 0, 0
            mass_before, moment_before = prefix(max(lo, j) - 1)
            return mass_to_hi - mass_before, moment_to_hi - moment_before

        def threshold_sum(offset):
            # Number of integer pivot thresholds <= j+offset is
            # (j+offset+R+1)_+ - (j+offset-R)_+, plus a separate zero-threshold group.
            zero, _ = suffix(-offset)
            start_mass, start_moment = suffix(-offset - radius)
            end_mass, end_moment = suffix(radius + 1 - offset)
            pivot = (start_moment + (offset + radius + 1) * start_mass
                     - end_moment - (offset - radius) * end_mass)
            return zero + pivot_copies * pivot

        total += now * (DEN * threshold_sum(cap_offset)
                        + NUM * old * threshold_sum(joint_offset))
    return total


def literal_gain(radius, price_twice, n=1):
    """Independently enumerate ordered slots and gains, including outside ties."""
    choices = tuple(product((-1, 1), range(-radius, radius + 1)))
    thresholds = [(0, 1)] + [
        (tau, 2 * n * (depth(n) - 1)) for tau in range(-radius, radius + 1)
    ]

    def least_payoff(options, tau, twice):
        values = [(0, 0)] + [(2 * (bid - tau) - sign * twice, sign)
                             for sign, bid in options]
        highest = max(utility for utility, _ in values)
        return min(sign for utility, sign in values if utility == highest)

    total = 0
    for options in product(choices, repeat=4):
        for tau, copies in thresholds:
            old = least_payoff(options, tau, 0)
            now = least_payoff(options, tau, price_twice)
            total += copies * (DEN + NUM * old) * now
    return total


def first_optimum_twice(radius, gain=compressed_gain):
    """Smallest nonnegative half unit with nonnegative right derivative."""
    low, high = 0, 4 * radius
    while low < high:
        mid = (low + high) // 2
        if gain(radius, mid) > 0:
            low = mid + 1
        else:
            high = mid
    return low


def main():
    assert depth(1) == 5
    for r, samples in [(1, range(5)), (2, (0, 1, 3))]:
        for z in samples:
            assert diagonal_gain(r, z) == compressed_gain(r, z) == literal_gain(r, z)
    # Lower-bound certificate valid uniformly for R>=4096.
    bad_bound = Fraction(42, 8192)
    margin = LAMBDA / 6 - (1 + 2 * LAMBDA) * bad_bound
    assert margin > 0
    trajectories = []
    for r in (16, 32, 64, 128, 256):
        end = first_optimum_twice(r)
        g = compressed_gain(r, end)
        assert g <= 0
        if end:
            assert compressed_gain(r, end - 1) > 0
        if r <= 128:
            gains = [compressed_gain(r, z) for z in range(end + 1)]
            assert all(a > b for a, b in zip(gains, gains[1:]))
        trajectories.append({"R": r, "first_event_steps": end,
                             "first_optimal_price": str(Fraction(end, 2))})
    for r in (3, 8, 32):
        for z in range(4 * r + 1):
            assert diagonal_gain(r, z) == compressed_gain(r, z)
    r = 4096
    end = first_optimum_twice(r, diagonal_gain)
    points = (0, 1, 2, end - 1, end)
    gains = [diagonal_gain(r, z) for z in points]
    assert gains[0] > gains[1] > gains[2] > 0
    assert gains[-2] > 0 >= gains[-1]
    assert 2 * (r // 4096) <= end <= 2 * r
    trajectories.append({"R": r, "first_event_steps": end,
                         "first_optimal_price": str(Fraction(end, 2))})
    print(json.dumps({"literal_cross_checks": 8,
                      "additional_diagonal_cross_checks": sum(4 * v + 1 for v in (3, 8, 32)),
                      "uniform_gain_margin": str(margin),
                      "R4096_scaled_gains_by_twice_price": dict(zip(points, gains)),
                      "trajectories_N1": trajectories}, indent=2))



if __name__ == "__main__":
    main()
