#!/usr/bin/env python3
"""Stage37: exact posterior transport, funded local markets, and KL barriers.

All decisions are rational.  The local markets use genuine feedback for the
original row space span(1,1,1), but a complete solver has a cold certificate.
They are not asserted to be hard production histories.  The finite price grid
is a reference backend and every returned price is independently checked for
all feedback signs.  No new general LP complexity bound is asserted.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as F
from itertools import product
import json
from math import lcm
from pathlib import Path
from random import Random


def prod(xs):
    value = F(1)
    for x in xs:
        value *= x
    return value


def normalize(xs):
    total = sum(xs)
    assert total > 0
    return [x / total for x in xs]


def push(xs, kernel):
    assert len(xs) == len(kernel)
    assert all(all(x >= 0 for x in row) and sum(row) == 1 for row in kernel)
    return [sum(xs[i] * kernel[i][j] for i in range(len(xs)))
            for j in range(len(kernel[0]))]


def identity(size):
    return [[F(i == j) for j in range(size)] for i in range(size)]


def exponent(qs):
    return lcm(*(x.denominator for q in qs for x in q))


def kl_power(q, p, degree):
    """exp(degree * KL(q || p)), an exact rational for the chosen degree."""
    assert sum(q) == sum(p) == 1
    value = F(1)
    for qi, pi in zip(q, p):
        assert qi >= 0 and pi >= 0
        if qi:
            assert pi > 0 and (degree * qi).denominator == 1
            value *= (qi / pi) ** int(degree * qi)
    return value


def reward_power(q, multipliers, degree):
    return prod(m ** int(degree * qi) for qi, m in zip(q, multipliers) if qi)


def one_transport_check(p, q, multipliers, kernel):
    normalizer = sum(pi * m for pi, m in zip(p, multipliers))
    posterior = [pi * m / normalizer for pi, m in zip(p, multipliers)]
    pn, qn = push(posterior, kernel), push(q, kernel)
    degree = exponent([q, qn])
    lhs = reward_power(q, multipliers, degree)
    before = kl_power(q, p, degree)
    intermediate = kl_power(q, posterior, degree)
    after = kl_power(qn, pn, degree)
    assert lhs * intermediate == normalizer ** degree * before
    assert after <= intermediate
    assert lhs * after <= normalizer ** degree * before
    return pn, qn


def random_transport_checks():
    rng = Random(3701)
    count = 0
    for size in range(2, 7):
        for _ in range(50):
            p = normalize([F(rng.randrange(1, 9)) for _ in range(size)])
            counts = [0] * size
            for _ in range(12):
                counts[rng.randrange(size)] += 1
            q = [F(x, 12) for x in counts]
            mult = [F(rng.randrange(1, 15), 8) for _ in range(size)]
            z = sum(x * y for x, y in zip(p, mult))
            if z > 1:
                mult = [x / z for x in mult]
            # Rectangular kernels include deletion/merging of account states.
            target_size = rng.randrange(1, size + 2)
            kernel = []
            for _ in range(size):
                row = [F(0)] * target_size
                row[rng.randrange(target_size)] += F(1, 2)
                row[rng.randrange(target_size)] += F(1, 2)
                kernel.append(row)
            one_transport_check(p, q, mult, kernel)
            count += 1
    return {"exact_posterior_and_data_processing_checks": count}


def gain(menu, price, feedback):
    side, coordinates, bid = menu
    utility = max(F(0), *(bid - side * price[i] for i in coordinates))
    tied = [side * feedback[i] for i in coordinates
            if bid - side * price[i] == utility]
    if utility == 0:
        tied.append(0)
    assert tied
    return min(tied)


def clear(menus, wealth):
    # All menu intercepts lie in [-2,2]. Coordinatewise clipping into this
    # box cannot increase the total unit-demand potential.
    candidates = product(range(-2, 3), repeat=3)
    best = None
    for price in candidates:
        value = sum(w * max(F(0), *(bid - side * price[i] for i in coords))
                    for (side, coords, bid), w in zip(menus, wealth))
        if best is None or (value, price) < best:
            best = (value, price)
    price = best[1]
    # This directly certifies all sign feedback used by this market interface.
    for signs in product((-1, 1), repeat=3):
        assert sum(w * gain(menu, price, signs)
                   for menu, w in zip(menus, wealth)) <= 0
    return price


def copying_kernel(menus, share):
    index = {menu: i for i, menu in enumerate(menus)}
    kernel = identity(len(menus))
    for i, (side, coords, bid) in enumerate(menus):
        kernel[i] = [F(0)] * len(menus)
        kernel[i][i] += 1 - share
        for coordinate in coords:
            kernel[i][index[(side, (coordinate, coordinate), bid)]] += share / 2
    return kernel


def funded_market_trace():
    menus = [(side, coords, F(1 if side == 1 else 2))
             for side in (1, -1) for coords in product(range(3), repeat=2)]
    # True comparator: positive menus for C=span(1,1,1). Its demand guesses
    # agree on overlaps. Copying an existing menu entry preserves this truth.
    q = [F(1, 9) if menu[0] == 1 else F(0) for menu in menus]
    wealth = [F(2 + (i * 7 + 3) % 13) for i in range(len(menus))]
    p0, q0 = normalize(wealth), q[:]
    start_cash = sum(wealth)
    stake, child_eta, investment = F(1, 16), F(1, 32), F(1, 8)
    child_kernel = copying_kernel(menus, F(1))
    trace, rows, all_q = [], [], [q[:]]
    distinct_prices = set()
    differing_returns = 0
    for t in range(12):
        before = wealth[:]
        p = normalize(before)
        proposal = clear(menus, before)
        child_in = [investment * x for x in push(before, child_kernel)]
        returned_price = clear(menus, child_in)
        # Every price receives genuine valid labels for span(1,1,1): all
        # positive. Its orthogonal complement has no nonzero nonnegative ray.
        labels = (1, 1, 1)
        child_gain = [gain(menu, returned_price, labels) for menu in menus]
        child_multiplier = [1 + child_eta * g for g in child_gain]
        child_out = [x * m for x, m in zip(child_in, child_multiplier)]
        assert sum(child_out) <= sum(child_in)
        refund = [sum(row[j] * child_multiplier[j] for j in range(len(menus)))
                  for row in child_kernel]
        assert investment * sum(w * mu for w, mu in zip(before, refund)) == sum(child_out)
        feedback = tuple((1 if x > y else -1) if x != y else z
                         for x, y, z in zip(returned_price, proposal, labels))
        parent_gain = [gain(menu, proposal, feedback) for menu in menus]
        multiplier = [(1 - investment) * (1 + stake * g) + investment * mu
                      for g, mu in zip(parent_gain, refund)]
        paid = [w * m for w, m in zip(before, multiplier)]
        assert min(paid) > 0 and sum(paid) <= sum(before)
        kernel = copying_kernel(menus, F(1, 2)) if t in (2, 5, 9) else identity(len(menus))
        pn, qn = one_transport_check(p, q, multiplier, kernel)
        wealth = push(paid, kernel)
        assert normalize(wealth) == pn
        rows.append((q[:], multiplier))
        q = qn
        all_q.append(q[:])
        distinct_prices.update((proposal, returned_price))
        differing_returns += proposal != returned_price
        trace.append({"step": t, "proposal": proposal,
                      "child_return": returned_price, "true_labels": labels,
                      "parent_feedback": feedback,
                      "cash_before": str(sum(before)), "cash_after": str(sum(wealth)),
                      "child_in": str(sum(child_in)), "child_out": str(sum(child_out)),
                      "posterior_transport": t in (2, 5, 9)})
    degree = exponent(all_q)
    accumulated = prod(reward_power(qt, mt, degree) for qt, mt in rows)
    end_cash, pn = sum(wealth), normalize(wealth)
    initial_kl = kl_power(q0, p0, degree)
    final_kl = kl_power(q, pn, degree)
    # Full-execution certificate: only the initial KL is charged.
    assert accumulated * final_kl <= (end_cash / start_cash) ** degree * initial_kl
    assert accumulated * final_kl <= initial_kl
    return {"original_positive_space": [[1, 1, 1]],
            "cold_original_certificate": [1, 1, 1],
            "scope": "funded local market with genuine LP feedback; not a canonical hard search",
            "steps": len(trace), "cleared_quotes": 2 * len(trace),
            "all_sign_clearance_checks": 16 * len(trace),
            "funded_account_updates": 2 * len(trace) * len(menus),
            "nonidentity_posterior_transports": 3,
            "distinct_prices": len(distinct_prices),
            "parent_child_price_differences": differing_returns,
            "whole_execution_common_exponent": degree,
            "whole_execution_kl_certificate": True,
            "trace": trace}


def pow_two_log(value):
    assert value > 0
    n, d = value.numerator, value.denominator
    assert n & (n - 1) == d & (d - 1) == 0
    return n.bit_length() - d.bit_length()


def dyadic_kl(q, p):
    return sum(qi * pow_two_log(qi / pi) for qi, pi in zip(q, p) if qi)


def cyclic_boost_check():
    p = [F(1, 7)] * 7
    initial = p[:]
    groups = ((0,), (1, 2), (3, 4, 5, 6))
    rows = []
    for group in groups:
        assert sum(p[i] for i in group) == F(1, 7)
        next_p = [p[i] * (8 if i in group else 1) / 2 for i in range(7)]
        assert sum(next_p) == 1
        step_kl = dyadic_kl(next_p, p)
        assert step_kl == F(5, 7)
        # Demand 2 at all slots. Selected group has strictly largest
        # remaining demand at this integer proposal; all-positive labels
        # are valid for the original positive ray (1,...,1).
        proposal = tuple(0 if i in group else 2 for i in range(7))
        remainder = tuple(2 - x for x in proposal)
        assert all(remainder[i] == 2 for i in group)
        rows.append({"boosted_slots": group, "proposal": proposal,
                     "before": [str(x) for x in p],
                     "after": [str(x) for x in next_p],
                     "step_kl_in_log2_units": str(step_kl)})
        p = next_p
    assert p == initial
    # Independent path laws: P always uses m0; Q cycles m1,m2,m0.
    # Both terminal marginals are m0, but their joint path KL is 9/7 log 2.
    m0 = [F(1, 7), F(2, 7), F(4, 7)]
    m1 = [F(4, 7), F(1, 7), F(2, 7)]
    m2 = [F(2, 7), F(4, 7), F(1, 7)]
    laws = [m0, m1, m2, m0]
    joint_kl = F(0)
    total_q = F(0)
    for states in product(range(3), repeat=4):
        qp = prod(laws[t][state] for t, state in enumerate(states))
        pp = prod(m0[state] for state in states)
        total_q += qp
        joint_kl += qp * pow_two_log(qp / pp)
    assert total_q == 1 and joint_kl == F(9, 7)
    return {"delta": "1/7", "boost": 8, "normalizer": 2,
            "squared_leaf_growth": 2,
            "returns_to_same_distribution": True,
            "adjacent_kl_per_three_steps_in_log2_units": "15/7",
            "joint_path_kl_with_equal_endpoint_marginals_in_log2_units": str(joint_kl),
            "joint_paths_enumerated": 81,
            "true_local_lp_ray": [1] * 7,
            "scope": "legal true-LP local top bands; not a full inherited-prefix production trace",
            "trace": rows}


def common_truth_kernel_barrier():
    # Row space x0=x1+x2. Both rays are minimal-support positive circuits.
    u, v, dual = (1, 1, 0), (1, 0, 1), (-1, 1, 1)
    assert sum(a * b for a, b in zip(u, dual)) == 0
    assert sum(a * b for a, b in zip(v, dual)) == 0
    rows = []
    for slots in range(1, 8):
        a = set(product((0, 1), repeat=slots))
        b = set(product((0, 2), repeat=slots))
        common = (0,) * slots
        assert a & b == {common}
        old_mass = F(1, 2 ** slots)
        new_mass = F(2, 7) ** slots
        assert new_mass < old_mass
        rows.append({"slots": slots, "support_size_each": 2 ** slots,
                     "common_old_mass": str(old_mass),
                     "required_boosted_common_mass": str(new_mass),
                     "strict_forced_common_mass_gap": str(old_mass - new_mass)})
    hit_rows = []
    for slots in range(2, 9):
        mass = F(1, 4)
        iid_hit = 1 - (1 - mass) ** slots
        copied_hit = mass
        assert copied_hit < iid_hit
        hit_rows.append({"slots": slots, "iid_hit": str(iid_hit),
                         "copied_entry_hit": str(copied_hit)})
    return {"positive_circuits": [u, v], "orthogonal_row": dual,
            "proposal": [0, -2, -2], "valid_true_labels": [1, 1, 1],
            "delta": "1/4", "boost": 4, "normalizer": "7/4",
            "leaf_growth": "8/7", "circuits_checked": 2,
            "common_support_flow_obstruction": rows,
            "truth_preserving_copying_hit_loss": hit_rows,
            "scope": "same original LP, common truth-preserving stochastic transport interface; not an LP lower bound"}


def layered_circuit_barrier():
    # C={x : x_0=x_(j,0)+x_(j,1) for every layer j}. Its nonnegative
    # minimal-support circuits choose one coordinate from each layer.
    finite_checks = []
    for layers in (2, 4, 6):
        circuits = [frozenset([0] + [1 + 2 * j + bit for j, bit in enumerate(bits)])
                    for bits in product((0, 1), repeat=layers)]
        for slots in (1, 2, 3):
            checked = 0
            for menu in product(range(2 * layers + 1), repeat=slots):
                seen = frozenset(menu)
                compatible = [support for support in circuits if seen <= support]
                if not compatible:
                    continue
                forced = set.intersection(*(set(support) for support in compatible))
                assert forced == set(seen) | {0}
                checked += 1
            finite_checks.append({"layers": layers, "slots": slots,
                                  "circuits": len(circuits), "compatible_menu_states": checked})
    # Legal inherited light prefix for any one of these true circuits.
    layers, slots = 32, 7  # Include a possible extra pivot among the seven slots.
    m = [F(1, layers + 1)] * (layers + 1)
    delta, boost = F(1, 4), F(4)
    normalizer = 1 + (boost - 1) * delta
    coordinate = 1
    history = []
    for depth in range(3):
        assert m[coordinate] < delta
        order = [coordinate] + [i for i in range(layers + 1) if i != coordinate]
        amount = [F(0)] * (layers + 1)
        left = delta
        for i in order:
            amount[i] = min(m[i], left)
            left -= amount[i]
        assert left == 0 and amount[coordinate] == m[coordinate]
        previous = m[coordinate]
        m = [(mi + (boost - 1) * ai) / normalizer for mi, ai in zip(m, amount)]
        assert sum(m) == 1
        # At depth d, true positive demands are one, threshold d, and the
        # selected coordinate price is -(d+1); other prices are one. Thus only
        # this coordinate is above threshold, and the edge is light.
        history.append({"depth": depth, "inherited_threshold": depth,
                        "selected_coordinate_price": -(depth + 1),
                        "other_coordinate_prices": 1,
                        "selected_mass_before": str(previous),
                        "selected_mass_after": str(m[coordinate]), "edge": "light"})
    assert m[coordinate] > delta
    initial_hit_cap = 1 - F(layers, layers + 1) ** slots
    menu_slots = slots - 1  # The extra retained position is only a pivot.
    required_hit = 1 - (1 - delta) ** menu_slots
    exact_iid_hit = 1 - (1 - m[coordinate]) ** menu_slots
    assert initial_hit_cap < required_hit < exact_iid_hit
    # If a convention also samples absent coordinates with their absent
    # demand tags, touching either coordinate of a layer reveals that layer.
    # The same argument then uses its initial layer-touch probability.
    all_coordinate_cap = 1 - F(2 * layers - 1, 2 * layers + 1) ** slots
    assert all_coordinate_cap < required_hit
    full_m = [F(1, 2 * layers + 1)] * (2 * layers + 1)
    full_history = []
    for depth in range(4):
        assert full_m[coordinate] < delta
        # Positive circuit support is 0..layers; the other coordinates have
        # absent demand tags and are ranked after that entire support.
        order = [coordinate] + [i for i in range(2 * layers + 1) if i != coordinate]
        amount, left = [F(0)] * len(full_m), delta
        for i in order:
            amount[i] = min(full_m[i], left)
            left -= amount[i]
        assert left == 0 and all(amount[i] == 0 for i in range(layers + 1, len(full_m)))
        previous = full_m[coordinate]
        full_m = [(mi + (boost - 1) * ai) / normalizer for mi, ai in zip(full_m, amount)]
        full_history.append({"depth": depth, "inherited_threshold": depth,
                             "selected_mass_before": str(previous),
                             "selected_mass_after": str(full_m[coordinate])})
    assert full_m[coordinate] > delta
    assert required_hit < 1 - (1 - full_m[coordinate]) ** menu_slots
    return {"finite_support_intersection_checks": finite_checks,
            "general_space": "x_0 = x_(j,0)+x_(j,1) for all layers j",
            "large_instance": {"layers": layers, "physical_coordinates": 2 * layers + 1,
                               "circuits": 2 ** layers, "retained_slots": slots,
                               "current_menu_slots": menu_slots,
                               "initial_hit_cap": str(initial_hit_cap),
                               "all_coordinate_prior_layer_hit_cap": str(all_coordinate_cap),
                               "required_constant_hit": str(required_hit),
                               "boosted_iid_hit": str(exact_iid_hit),
                               "light_prefix": history,
                               "all_coordinate_prior_light_prefix": full_history,
                               "next_threshold": 3, "next_selected_price": -4},
            "scope": "legal true-LP inherited light prefix and a common truth-preserving transport obstruction; not a canonical cash history or an LP lower bound"}


def drift_counterexample():
    # q changes only after a legal posterior has been formed. A KL between
    # successive comparators does not bound the wallet-dependent drift.
    rows = []
    old_q, new_q = [F(1, 2), F(1, 2)], [F(3, 4), F(1, 4)]
    for bits in (4, 16, 64, 256):
        old_p = [F(1, 2 ** bits), 1 - F(1, 2 ** bits)]
        degree = 4
        drift_factor = kl_power(new_q, old_p, degree) / kl_power(old_q, old_p, degree)
        comparator_step = kl_power(new_q, old_q, degree)
        # Four times the drift is log((27/16)*(2^B-1)); the step KL is fixed.
        assert drift_factor == F(27, 16) * (2 ** bits - 1)
        assert comparator_step == F(27, 16)
        assert drift_factor / comparator_step == 2 ** bits - 1
        rows.append({"wallet_bits": bits,
                     "exp_four_times_comparator_kl": str(comparator_step),
                     "exp_four_times_wallet_drift": str(drift_factor)})
    return {"old_comparator": [str(x) for x in old_q],
            "new_comparator": [str(x) for x in new_q],
            "cases": rows,
            "scope": "exact comparator drift identity; arbitrary valid positive wallet interface"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", type=Path)
    args = parser.parse_args()
    report = {"arithmetic": "exact Fraction comparisons and cleared logarithmic exponents",
              "posterior_transport": random_transport_checks(),
              "funded_local_market": funded_market_trace(),
              "cyclic_hidden_boosts": cyclic_boost_check(),
              "common_truth_kernel": common_truth_kernel_barrier(),
              "layered_circuit_kernel": layered_circuit_barrier(),
              "uncontrolled_comparator_drift": drift_counterexample(),
              "new_general_tree_rate": None,
              "new_general_bound_claimed": False}
    if args.record:
        args.record.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
