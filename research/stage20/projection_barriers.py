"""Exact barriers to two proposed four-slot -> three-dimensional shortcuts.

1. A pivot fully boosted at its creation need not lie in the next heavy set.
   The current certified parameters permit negative expected gain with that
   forced pivot and only three independent draws.
2. Summing a separable four-dimensional staircase along common translations
   can create Omega(m^6) genuine projected affine regions from 4m thresholds.
3. One worst-tie feedback can turn unit wealth into a full-rank staircase
   matrix, ruling out a uniformly bounded exact separable-product expansion.

These are exact interface/algebra examples.  Neither is claimed to be a
canonical market trajectory of an LP, nor a lower bound on all data structures.
"""

from fractions import Fraction
from itertools import product
import json
from pathlib import Path
from random import Random


def boost_distribution(weights, order, delta, boost):
    remaining = delta
    result = list(weights)
    for i in order:
        covered = min(weights[i], remaining)
        result[i] += (boost - 1) * covered
        remaining -= covered
    assert remaining == 0
    normalization = 1 + (boost - 1) * delta
    result = tuple(x / normalization for x in result)
    assert sum(result) == 1
    return result


def pivot_band(weights, surplus, pivot, gamma, delta):
    order = sorted(range(len(weights)), key=lambda i: (-surplus[i], i))
    position = order.index(pivot)
    left = sum(weights[i] for i in order[:position])
    right = left + weights[pivot]
    assert left < delta and gamma < right
    above = sum(w for w, d in zip(weights, surplus) if d > surplus[pivot])
    weak_above = sum(w for w, d in zip(weights, surplus) if d >= surplus[pivot])
    assert above <= delta and weak_above >= gamma
    return order, left, right


def category_expectation(high_mass, pivot_mass, draws, forced_pivot):
    # Types H, B, U have current surpluses 4, 3, 0; the old threshold is 2.
    probabilities = (high_mass, 1 - high_mass - pivot_mass, pivot_mass)
    surplus = (4, 3, 0)
    feedback = (1, -1, -1)
    result = Fraction(0)
    for categories in product(range(3), repeat=draws):
        probability = Fraction(1)
        for category in categories:
            probability *= probabilities[category]
        bids = (*categories, 2) if forced_pivot else categories
        utility = max(0, *(surplus[c] - 2 for c in bids))
        gains = ([0] if utility == 0 else []) + [feedback[c] for c in bids
                                                          if surplus[c] - 2 == utility]
        result += probability * min(gains)
    return result


def pivot_counterexample(n, delta, boost, gamma, top_count, chosen_boosted):
    weights = (Fraction(1, n),) * n
    old_pivot = top_count - 1
    root_surplus = tuple(2 if i < top_count else 1 for i in range(n))
    assert sum(w for w, d in zip(weights, root_surplus) if d > 0) > delta
    root_order, root_left, root_right = pivot_band(
        weights, root_surplus, old_pivot, gamma, delta)
    next_weights = boost_distribution(weights, root_order, delta, boost)
    # The old pivot receives a full boost, not merely a cutoff fragment.
    assert Fraction(top_count, n) == delta
    assert next_weights[old_pivot] == boost * weights[old_pivot] / (1 + (boost - 1) * delta)
    high = set(range(chosen_boosted)) | {top_count}
    assert old_pivot not in high
    next_surplus = tuple(4 if i in high else 0 if i == old_pivot else 3 for i in range(n))
    assert sum(w for w, d in zip(next_weights, next_surplus) if d > 2) > delta
    new_pivot = top_count
    _, next_left, next_right = pivot_band(
        next_weights, next_surplus, new_pivot, gamma, delta)
    # Constant true demands, an integer child return, and a consistent all-plus
    # label reproduce the required feedback exactly, including equal prices.
    demands = (10,) * n
    proposal = tuple(a - d for a, d in zip(demands, next_surplus))
    returned = (6,) * n
    labels = (1,) * n
    actual_feedback = tuple((1 if x > p else -1) if x != p else z
                            for x, p, z in zip(returned, proposal, labels))
    assert all(a - x == 4 for a, x in zip(demands, returned))
    assert actual_feedback == tuple(1 if i in high else -1 for i in range(n))
    f = sum(next_weights[i] for i in high)
    pivot_mass = next_weights[old_pivot]
    three = category_expectation(f, pivot_mass, 3, forced_pivot=True)
    four = category_expectation(f, pivot_mass, 4, forced_pivot=False)
    assert three == 1 - 2 * (1 - f)**3 + pivot_mass**3 < 0
    assert four == 1 - 2 * (1 - f)**4 + pivot_mass**4 > 0
    return {
        "dimension": n,
        "delta": delta,
        "boost": boost,
        "gamma_checked": gamma,
        "valid_gamma_closed_lower": max(root_left, next_left),
        "valid_gamma_open_upper": min(delta, root_right, next_right),
        "old_pivot_index": old_pivot,
        "new_pivot_index": new_pivot,
        "old_pivot_root_band_interval": [root_left, root_right],
        "new_pivot_child_band_interval": [next_left, next_right],
        "old_pivot_mass_after_full_boost": pivot_mass,
        "heavy_correct_mass": f,
        "forced_old_pivot_and_three_draws_mean_gain": three,
        "four_independent_draws_mean_gain": four,
        "three_draw_log_gain_upper_bound_eta_35_512": Fraction(35, 512) * three,
        "old_pivot_group_root_gain": 0,
        "old_pivot_group_first_active_level": 1,
        "all_demands": 10,
        "child_return_all_coordinates": 6,
        "all_child_labels": 1,
        "all_current_feedback_checks": n,
        "scope": "valid threshold/boost/child-success/feedback interface, not a proved canonical LP market trajectory",
    }


def threshold_data(m, spacing=20):
    offsets = tuple((r + 1) * 50 * (m + 1)**2 for r in range(3))
    thresholds = tuple(tuple(offset + spacing * (m + 1) * i for i in range(1, m + 1))
                       for offset in offsets)
    reference = tuple(spacing * j for j in range(1, m + 1))
    cuts = tuple(tuple(sorted(a - b for a in row for b in reference)) for row in thresholds)
    assert all(len(set(row)) == m * m for row in cuts)
    boxes = tuple((offset, offset + spacing * (m + 1) * m + spacing) for offset in offsets)
    assert all(boxes[r][1] < boxes[r + 1][0] for r in range(2))
    radius = 4 * max(hi for _, hi in boxes)
    return (*thresholds, reference), cuts, boxes, radius


def fiber_value(offsets, thresholds, radius, alpha):
    """Exact sum along x=(u1+v,u2+v,u3+v,v), by sorted event sweep.

    Only O(m) one-dimensional intervals are visited.  Thus the projected
    region lower bound is expressly NOT a lower bound on evaluating one fiber.
    """
    offsets = (*offsets, 0)
    lower = max(-radius - u for u in offsets)
    upper = min(radius - u for u in offsets)
    if lower > upper:
        return Fraction(0)
    endpoints = sorted({lower, upper + 1,
                        *(a - u for row, u in zip(thresholds, offsets) for a in row
                          if lower < a - u <= upper)})
    powers = tuple(alpha**i for i in range(sum(map(len, thresholds)) + 1))
    answer = Fraction(0)
    for left, right in zip(endpoints, endpoints[1:]):
        active = sum(a <= left + u for row, u in zip(thresholds, offsets) for a in row)
        answer += (right - left) * powers[active]
    return answer


def brute_fiber(offsets, thresholds, radius, alpha):
    offsets = (*offsets, 0)
    lower = max(-radius - u for u in offsets)
    upper = min(radius - u for u in offsets)
    powers = tuple(alpha**i for i in range(sum(map(len, thresholds)) + 1))
    return sum(powers[sum(a <= v + u for row, u in zip(thresholds, offsets) for a in row)]
               for v in range(lower, upper + 1))


def check_projection(m, alpha=Fraction(2)):
    thresholds, cuts, boxes, radius = threshold_data(m)
    representatives = []
    for r in range(3):
        endpoints = (boxes[r][0], *cuts[r], boxes[r][1])
        # Residues keep the other families away from the two lattice points
        # at the tested collision, and avoid simultaneous threshold exchanges.
        representatives.append(tuple(a + (3 + 4 * r) for a, b in zip(endpoints, endpoints[1:])
                                     if a + (3 + 4 * r) < b))
        assert len(representatives[-1]) == m * m + 1
    checked = 0
    for axis in range(3):
        others = tuple(r for r in range(3) if r != axis)
        for i, a in enumerate(thresholds[axis]):
            for j, b in enumerate(thresholds[3]):
                for values in product(*(representatives[r] for r in others)):
                    offsets = [0] * 3
                    offsets[axis] = a - b
                    for r, value in zip(others, values):
                        offsets[r] = value
                    below, above = list(offsets), list(offsets)
                    below[axis] -= 1
                    above[axis] += 1
                    delta2 = (fiber_value(above, thresholds, radius, alpha)
                              - 2 * fiber_value(offsets, thresholds, radius, alpha)
                              + fiber_value(below, thresholds, radius, alpha))
                    other_depth = sum(t <= b + offsets[r] for r in others for t in thresholds[r])
                    expected = -(alpha - 1)**2 * alpha**(i + j + other_depth)
                    assert delta2 == expected < 0
                    checked += 1
    brute_checks = 0
    if m <= 2:
        rng = Random(2000 + m)
        for _ in range(3):
            offsets = tuple(rng.choice(row) for row in representatives)
            assert fiber_value(offsets, thresholds, radius, alpha) == brute_fiber(
                offsets, thresholds, radius, alpha)
            brute_checks += 1
    return {
        "thresholds_per_coordinate": m,
        "total_historical_outside_thresholds": 4 * m,
        "alpha": alpha,
        "original_four_dimensional_constant_regions": (m + 1)**4,
        "distinct_reference_collision_cuts_per_projected_axis": m * m,
        "projected_affine_region_lower_bound": (m * m + 1)**3,
        "nonzero_second_difference_checks": checked,
        "independent_brute_fiber_checks": brute_checks,
        "radius": radius,
        "scope": "separable synthetic wealth; exact explicit-affine-partition obstruction, not a general data-structure lower bound",
    }


def convert(value):
    if isinstance(value, Fraction):
        return str(value)
    if isinstance(value, dict):
        return {key: convert(v) for key, v in value.items()}
    if isinstance(value, (tuple, list)):
        return [convert(v) for v in value]
    return value


def determinant(matrix):
    """Independent exact elimination, with no staircase determinant formula."""
    rows = [list(map(Fraction, row)) for row in matrix]
    value = Fraction(1)
    for column in range(len(rows)):
        pivot = next((i for i in range(column, len(rows)) if rows[i][column]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != column:
            rows[column], rows[pivot] = rows[pivot], rows[column]
            value = -value
        entry = rows[column][column]
        value *= entry
        for i in range(column + 1, len(rows)):
            ratio = rows[i][column] / entry
            for j in range(column + 1, len(rows)):
                rows[i][j] -= ratio * rows[column][j]
            rows[i][column] = Fraction(0)
    return value


def rank_barrier():
    eta, investment = Fraction(35, 512), Fraction(3, 65536)
    gain_size = (1 - investment) * eta
    a, b = 1 + gain_size, 1 - gain_size
    assert 0 < b < a
    cases = []
    for rank in range(1, 11):
        matrix = []
        for i in range(1, rank + 1):
            row = []
            for j in range(1, rank + 1):
                utilities = (0, i, j, -1, -2)
                feedback = (0, 1, -1, 1, 1)
                maximum = max(utilities)
                gain = min(g for u, g in zip(utilities, feedback) if u == maximum)
                assert gain == (1 if i > j else -1)
                # Parent kept (1-c), the leaf child returns exactly c.
                wealth = (1 - investment) * (1 + eta * gain) + investment
                assert wealth == (a if i > j else b)
                row.append(wealth)
            matrix.append(row)
        actual = determinant(matrix)
        assert actual == b * (b - a)**(rank - 1) != 0
        cases.append({"slice_size": rank, "matrix_entries_checked": rank * rank,
                      "determinant": actual, "exact_rank": rank,
                      "minimum_separable_terms": rank})
    return {
        "eta": eta,
        "investment": investment,
        "below_diagonal_wealth": a,
        "diagonal_and_above_wealth": b,
        "determinant_formula": "b*(b-a)^(r-1)",
        "cases": cases,
        "total_entry_checks": sum(c["matrix_entries_checked"] for c in cases),
        "scope": "one completed leaf-probe update on a four-slot market slice; no full canonical LP trace asserted",
        "excluded": "exact sum of fewer than r products of one-coordinate functions",
        "not_excluded": ["piecewise comparison-region representation",
                         "triangular or semiseparable kernels",
                         "approximate low-rank representation with a separate error proof",
                         "a general Q^3 implicit data structure"],
    }


def run():
    pivot = [pivot_counterexample(80, Fraction(1, 5), Fraction(4), Fraction(3, 16), 16, 6),
             pivot_counterexample(260, Fraction(47, 260), Fraction(501, 250)**2,
                                  Fraction(9, 50), 47, 18)]
    projection = [check_projection(m) for m in range(1, 5)]
    # Also use exactly the effective multiplier after a leaf child returns
    # unchanged wealth: (1-c)(1+eta)+c = 1+(1-c)eta.
    eta, investment = Fraction(35, 512), Fraction(3, 65536)
    projection.append(check_projection(2, 1 + (1 - investment) * eta))
    return convert({
        "pivot_counterexamples": pivot,
        "projection_examples": projection,
        "one_feedback_rank_barrier": rank_barrier(),
        "total_nonzero_crease_checks": sum(x["nonzero_second_difference_checks"] for x in projection),
        "conclusion": "No Q^3 general selector theorem follows from forcing an old pivot, explicitly integrating common-translation fibers, or assuming polynomial exact separable rank.",
        "not_claimed": ["Canonical LP reachability of these proposal histories",
                        "A lower bound on every implicit integration data structure",
                        "A change to the general exponent 181.86"],
    })


if __name__ == "__main__":
    result = run()
    Path(__file__).with_name("projection_barriers.json").write_text(
        json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result, indent=2, sort_keys=True))
