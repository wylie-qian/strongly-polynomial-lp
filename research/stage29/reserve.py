"""Exact checks for fixed-root transfer of dormant expert weights."""

from fractions import Fraction as Q
from itertools import permutations
import json
from math import comb, lcm, perm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage28.clip import boosted_count
from research.stage28.threshold import PARAMETERS
from research.stage28.tree import FEE, lower_log, upper_log


TEST_GROUPS = {5: (19, 3), 6: (23, 3), 7: (35, 4)}


def repeated_prefix(slots, delta, density, steps):
    """Choose a finite uniform support on which every cutoff is exact."""
    lengths = [delta / density**age for age in range(steps + 1)]
    support = (slots + 1)**2 * lcm(*(x.denominator for x in lengths))
    sizes = [int(support * x) for x in lengths]
    assert all(Q(size, support) == length
               for size, length in zip(sizes, lengths, strict=True))
    assert all(first > second >= slots + 1
               for first, second in zip(sizes, sizes[1:]))

    # Every selected slot had been selected at all previous steps.
    for age, size in enumerate(sizes):
        assert Q(size, support) * density**age == delta
    high = sizes[-1]
    remainder = sizes[-2] - high
    assert high >= slots + 1 and remainder >= slots + 1
    assert support >= 2 * comb(slots + 1, 2)
    return support, high, remainder


def compare_activation(k, delta, density, steps, alpha, reserve, decay):
    support, high, remainder = repeated_prefix(k, delta, density, steps)
    boosted_mass = delta * density
    high_position_count = int(k * boosted_mass)
    counts = boosted_count(k, boosted_mass, alpha)
    balanced_counts = boosted_count(k, boosted_mass, Q(0))
    j = high_position_count
    assert balanced_counts[j] > 0 and counts[j] > 0
    size = perm(high, j + 1) * perm(remainder, k - j)
    root_weight = reserve * decay**steps
    root_mass = root_weight * Q(size, support**(k + 1))
    activation_factor = counts[j] / (comb(k, j) * delta**(j + 1) * (1-delta)**(k-j))

    # Compute the terminal mass from conditional draws, including the pivot.
    slot_mass = density**steps / support
    assert high * slot_mass == delta
    assert remainder * slot_mass == boosted_mass - delta
    required_high = Q(perm(high, j + 1), high**(j + 1))
    required_low = perm(remainder, k - j) * (slot_mass / (1-delta))**(k-j)
    terminal_mass = counts[j] / comb(k, j) * required_high * required_low
    assert terminal_mass == activation_factor * size * slot_mass**(k + 1)
    assert 0 < terminal_mass < 1

    base = density**(k + 1) / decay
    assert terminal_mass / root_mass == activation_factor / reserve * base**steps

    # The permutation average applies to any root measure of this total mass,
    # even when some experts repeat a slot.
    arbitrary_root_average = root_weight * Q(size, perm(support, k + 1))
    assert arbitrary_root_average <= 2 * root_mass
    assert terminal_mass / arbitrary_root_average >= (
        activation_factor / (2 * reserve) * base**steps
    )
    return {
        "ordinary_edges": steps,
        "support_bits": support.bit_length(),
        "terminal_test_mass": float(terminal_mass),
        "terminal_to_independent_root_ratio": float(terminal_mass / root_mass),
    }


def permutation_audit():
    slots = tuple(range(6))
    descriptions = {(0, 1, 2): Q(3, 11), (3, 4, 2): Q(2, 11),
                    (5, 3, 1): Q(4, 11), (1, 1, 0): Q(2, 11)}
    original_high = (0, 1)
    original_remainder = (2, 3)
    masses = []
    cases = 0
    for order in permutations(slots):
        high = {order[index] for index in original_high}
        remainder = {order[index] for index in original_remainder}
        mass = sum(weight for (left, right, pivot), weight in descriptions.items()
                   if left in high and right in remainder and pivot in high and left != pivot)
        masses.append(mass)
        cases += 1
    distinct_total = sum(weight for menu, weight in descriptions.items()
                         if len(set(menu)) == 3)
    event_size = perm(len(original_high), 2) * len(original_remainder)
    average = distinct_total * Q(event_size, perm(len(slots), 3))
    assert sum(masses) / cases == average
    assert min(masses) <= average < max(masses)
    return {"permutations_checked": cases, "average": str(average)}


def finite_proposals(p, weak, density, normalizer):
    """Bound menus with too few distinct slots using only a fixed probe list."""
    k, delta, r = p.slots, p.delta, p.fanout
    groups, chosen = TEST_GROUPS[k]
    family = comb(groups, chosen)
    assert family <= r
    after_exclusion = comb(groups-1, chosen)
    small_menu_without_pivot = 1 - Q(comb(groups-k, chosen), after_exclusion)
    small_menu = 1 - Q(comb(groups-k+1, chosen), family)
    repeats, remainder = divmod(r, family)
    complete_hits = repeats * family * small_menu
    average_small_menu = (complete_hits + min(remainder, family * small_menu)) / r
    required_hit = 1 - (1-delta)**k
    assert max(small_menu_without_pivot, average_small_menu) < required_hit

    # The actual stage-28 phase-zero payment lower bound also exceeds the
    # return of these smaller menus on the relevant collections of probes.
    bad = lower_log(1-p.eta)
    epsilon = min(required_hit * lower_log(1+p.eta) + (1-required_hit) * bad,
                  required_hit * lower_log(1+p.eta*weak))
    h = (max(small_menu_without_pivot, average_small_menu) + required_hit) / 2
    assert epsilon - FEE > h * upper_log(1+p.eta) + (1-h) * upper_log(1-p.eta)
    exceptional_mass = (h-small_menu_without_pivot) / (1-small_menu_without_pivot)
    assert exceptional_mass > 0

    # Concentrate in the same subset by boosting only points inside it.
    sufficient_mass = delta * groups / chosen
    assert 0 < sufficient_mass < 1
    available_mass = delta * density
    extra_edges = 0
    while available_mass <= sufficient_mass:
        available_mass = 1 - (1-available_mass) / normalizer
        extra_edges += 1
    atom_limit = (available_mass-sufficient_mass) / (2 * groups)
    assert chosen * (available_mass / groups-atom_limit) > delta

    return {
        "groups": groups,
        "groups_in_each_probe": chosen,
        "distinct_probes": family,
        "extra_concentration_edges": extra_edges,
        "hit_upper_excluding_pivot_group": float(small_menu_without_pivot),
        "hit_upper_averaged_over_all_probes": float(average_small_menu),
        "target_hit": float(required_hit),
        "phase_zero_cash_forced_hit_lower": float(h),
        "forced_distinct_tuple_mass_lower": float(exceptional_mass),
    }


def checks():
    rows = {}
    for k, (p, alpha, _, weak, _) in PARAMETERS.items():
        delta = p.delta
        normalizer = 1 + (p.boost_root**2 - 1) * delta
        density = p.boost_root**2 / normalizer
        growth = p.boost_root / normalizer
        base = density**(k + 1) / p.decay
        counts = boosted_count(k, delta * density, alpha)
        activation = max(
            weight / (comb(k, j) * delta**j * (1-delta)**(k-j))
            for j, weight in enumerate(counts)
        )
        reserve = activation / (delta * base)
        assert 0 < delta < delta * density < 1 and growth > 1
        rows[k] = {
            "density": float(density),
            "future_transfer_with_geometric_root": float(base),
            "future_transfer_with_bounded_root": float(density**(k + 1)),
            "finite_proposals": finite_proposals(p, weak, density, normalizer),
            "comparisons": [
                compare_activation(k, delta, density, steps, alpha, reserve, p.decay)
                for steps in (1, 3, 8)
            ],
        }
        if k == 6:
            assert upper_log(1 / p.decay) < Q(".213") * lower_log(growth)
            rows[k]["exponent_gain_from_removing_decay_factor_upper"] = ".213"
    return {"parameters": rows, "fixed_root_permutation": permutation_audit()}


if __name__ == "__main__":
    print(json.dumps(checks(), indent=2))
