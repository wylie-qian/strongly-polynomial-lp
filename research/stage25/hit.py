"""Exact checks for fixed-width menu sampling and the pointwise-transfer bound."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.full_market import menu_gain
from research.stage24.cold import ColdLP
from research.stage24.rates import PARAMETERS


def iid_hit(mass, count):
    return 1 - (1 - mass)**count


def rate_certificate():
    """Cover all admissible delta and boost choices by exact inequalities."""
    rate = F(139, 5)
    numerator, denominator = rate.numerator, rate.denominator
    counts = {}
    for draws in range(2, 13):
        slots_with_pivot = draws + 1
        power = numerator - 2 * denominator * slots_with_pivot
        normalizer_power = numerator - denominator * slots_with_pivot
        ratio = F(power, numerator)
        cutoff = ratio / (1 + ratio)
        coefficient = ratio**power / (1 + ratio)**(2 * normalizer_power)
        intervals = [(F(0), cutoff)]
        checked = 0
        while intervals:
            lower, upper = intervals.pop()
            checked += 1
            assert checked <= 500
            best_hit = iid_hit(upper, draws)
            if best_hit <= F(1, 2):
                continue
            left = coefficient * ((2 * best_hit - 1) / (4 * best_hit))**(2 * denominator)
            right = min(t**power * (1 - t)**numerator for t in (lower, upper))
            if left < right:
                continue
            middle = (lower + upper) / 2
            intervals.extend([(lower, middle), (middle, upper)])
        counts[draws] = checked
    assert 2 * (13 + 1) > rate
    return {"strict_lower_bound": str(rate), "intervals_by_effective_width": counts}


def finite_cap_witness():
    """A finite nested path on which dropping the extra pivot factor fails."""
    arity, delta, boost = 7, F(1, 8), F(4)
    hit, rho, reserve = F(3, 5), F(3, 4), F(2)
    normalizer = 1 + (boost - 1) * delta
    density = boost / normalizer
    assert iid_hit(delta, arity - 1) < hit < iid_hit(delta, arity)

    test_mass, leakage = F(17, 128), F(1, 32)
    short_menu_hit = iid_hit(test_mass, arity - 1)
    assert short_menu_hit < hit
    mass_margin = test_mass * (1 - leakage) - delta
    assert mass_margin > 0
    failure_bound = (hit - short_menu_hit) / (2 * hit)
    atom_bound = min(leakage / 2, failure_bound * mass_margin**2)
    joint_probability = (hit * (1 - failure_bound) - short_menu_hit) / (1 - short_menu_hit)
    assert 0 < joint_probability < 1

    saturation = 0
    while (1 - delta) / normalizer**saturation > leakage / 2:
        saturation += 1
    alleged_cap = density**arity / rho
    for nested_depth in range(1, 500):
        pre_pivot_depth = nested_depth + saturation
        reserve_upper = (reserve * rho**pre_pivot_depth * alleged_cap**(pre_pivot_depth + 1)
                         * (delta / density**(nested_depth - 1))**(arity + 1))
        if reserve_upper < joint_probability:
            break
    else:
        raise AssertionError("no finite witness found")

    # Make every nested prefix exactly delta, rather than rounding its last slot.
    align = delta.denominator * density.numerator**(nested_depth - 1)
    min_slots = density**(pre_pivot_depth + 1) / atom_bound
    n = align * (1 + min_slots.numerator // (align * min_slots.denominator))
    previous_size = F(n)
    for depth in range(nested_depth):
        size = delta * n / density**depth
        assert size.denominator == 1 and 0 < size < previous_size
        assert size * density**depth / n == delta
        previous_size = size
    assert density**(pre_pivot_depth + 1) / n < atom_bound
    assert 1 - (1 - delta * density) / normalizer**saturation >= 1 - leakage / 2
    assert reserve_upper < joint_probability
    return {"nested_layers": nested_depth, "saturation_layers": saturation,
            "slots_decimal_digits": len(str(n)), "alleged_cap": float(alleged_cap),
            "joint_mass_upper": float(reserve_upper), "joint_mass_required": float(joint_probability)}


def systematic_counterexample():
    """A contiguous boost creates a new ordered tuple in systematic sampling."""
    def first_two_slots_probability(masses):
        start, step = F(0), F(1, 2)
        first, second = masses[:2]
        lower = max(start, first - step)
        upper = min(step, first, first + second - step)
        return max(F(0), upper - lower) / step

    before = (F(1, 4),) * 4
    after = (F(2, 5), F(1, 5), F(1, 5), F(1, 5))
    assert first_two_slots_probability(before) == 0
    assert first_two_slots_probability(after) == F(1, 5)
    return {"parent_tuple_mass": 0, "child_tuple_mass": "1/5"}


def real_feedback():
    """Use the real short-basis oracle on equal-coefficient same-side circuits."""
    menu_count = set_count = quotes = 0
    for n in range(2, 7):
        positive = [tuple(F(1) for _ in range(n))]
        negative = [tuple(F(int(i == j) - int(i == n - 1)) for i in range(n))
                    for j in range(n - 1)]
        oracle = ColdLP(positive, negative, 2)
        assert oracle.circuit_demands == [(1, dict.fromkeys(range(n), 0))]
        oracle.zero()
        child = (-1,) * n
        labels = oracle.quote(child).labels
        assert labels == (1,) * n and not oracle.failures
        quotes += len(oracle.history)
        for size in range(1, n):
            for top in combinations(range(n), size):
                proposal = tuple(-1 if i in top else 0 for i in range(n))
                feedback = tuple(label if x == y else (1 if x > y else -1)
                                 for x, y, label in zip(child, proposal, labels, strict=True))
                surplus = tuple(1 - y for y in proposal)
                assert max(1 - x for x in child) == 2
                assert tuple(i for i, value in enumerate(surplus) if value == 2) == top
                assert all(value > 0 for value in surplus)
                for arity in range(1, min(4, n) + 1):
                    good_menus = 0
                    for slots in product(range(n), repeat=arity):
                        gain = menu_gain(1, tuple((i, 1) for i in slots), proposal, feedback)
                        hits = any(i in top for i in slots)
                        assert gain == (1 if hits else -1)
                        good_menus += hits
                        menu_count += 1
                    assert good_menus == n**arity - (n - size)**arity
                    if n - size >= arity:
                        distinct_miss = F(comb(n - size, arity), comb(n, arity))
                        assert distinct_miss <= (1 - F(size, n))**arity
                set_count += 1
    return {"successful_quotes": quotes, "top_sets": set_count, "menu_gains": menu_count}


def current_effective_widths():
    """The current payment targets require the whole sampled width."""
    widths = {}
    for k in (4, 5, 6, 7):
        params = PARAMETERS[k]
        needed = (1 + params.epsilon / params.eta) / 2
        assert iid_hit(params.delta, k - 1) < needed < iid_hit(params.delta, k)
        widths[k] = k
    return widths


if __name__ == "__main__":
    print(json.dumps({"exponent_certificate": rate_certificate(),
                      "finite_witness": finite_cap_witness(),
                      "current_effective_widths": current_effective_widths(),
                      "systematic_counterexample": systematic_counterexample(),
                      "real_feedback": real_feedback()}, sort_keys=True))
