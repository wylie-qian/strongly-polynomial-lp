"""Exact Stage35 checks for proposed changes to the recursive selector.

These are local proof-interface checks, not trajectories of the production LP
solver.  In particular, a failed shortcut is not a lower bound for all LP
algorithms.  Run from any working directory with Python 3, no dependencies.
"""

from fractions import Fraction as Q
from itertools import product
from math import comb
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage32.transfer import phase_parameters
from research.stage32.rates import schedule


def qdata(value):
    return {"exact": str(value), "decimal": float(value)}


def compositions(parts, total):
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for tail in compositions(parts - 1, total - first):
            yield (first,) + tail


def balanced_menu(k, high_mass):
    """One forced high pivot, k other slots; balance all k+1 high counts."""
    menu_mean = (k + 1) * high_mass - 1
    lo = menu_mean.numerator // menu_mean.denominator
    assert 0 <= lo and lo + 1 <= k
    extra = menu_mean - lo
    counts = ((lo, 1 - extra), (lo + 1, extra))
    assert sum(w for _, w in counts) == 1
    assert sum((j + 1) * w for j, w in counts) == (k + 1) * high_mass
    return counts


def full_band_check():
    """Exhaust all nested tests in an eight-atom instance.

    Three atoms are possible old pivots, ordered by their old thresholds.
    A score in 0..3 records which of the three thresholds the atom exceeds.
    The five outside atoms can be aggregated by their scores.  All current
    atoms have mass 1/8.  Tests at every old threshold have mass at least 1/8.
    """
    na, nb, k = 3, 5, 6
    p, delta = Q(3, 8), Q(1, 8)
    counts = balanced_menu(k, p)
    total, best, witness = 0, Q(-1), None
    iid_bound = (1 - delta) ** (k + 1)
    for inside in product(range(na + 1), repeat=na):
        for outside in compositions(na + 1, nb):
            ha = [sum(s > t for s in inside) for t in range(na)]
            hb = [sum(outside[t + 1:]) for t in range(na)]
            if min(a + b for a, b in zip(ha, hb)) < 1:
                continue
            missed = Q(0)
            for t in range(na):
                if inside[t] > t:  # the actual old pivot hits its own test
                    continue
                missed += sum(w * (1 - Q(ha[t], na)) ** j *
                              (1 - Q(hb[t], nb)) ** (k - j)
                              for j, w in counts) / na
            last = na - 1
            at_last = (1 - Q(ha[last], na)) * sum(
                w * (1 - Q(ha[last], na)) ** j *
                (1 - Q(hb[last], nb)) ** (k - j)
                for j, w in counts)
            # The first inequality is the nested-threshold band lemma;
            # the second is the convex-order balanced-count inequality.
            assert missed <= at_last <= iid_bound
            total += 1
            if missed > best:
                best, witness = missed, [inside, outside]
    assert total == 3017 and best == Q(1184, 3125)
    return {"cases": total, "maximum_miss": qdata(best),
            "seven_iid_miss_bound": qdata(iid_bound), "witness": witness}


def prefix_obstruction():
    """The exact Stage32 geometries both fail after conditioning on a prefix.

    Split the old boosted band A into B,F,D, with B a nonempty lower-threshold
    prefix.  F has mass strictly greater than delta, B and F are disjoint.
    All old pivots in B miss F.  The balanced k+1 scheme therefore has only
    its k other slots left to hit F.  Its hit rate is below 1/2 in BOTH
    currently used geometries.
    """
    result = {}
    for k in (5, 6):
        tree, *_ = phase_parameters(k)
        delta, lam = tree.delta, tree.boost_root ** 2
        norm = 1 + (lam - 1) * delta
        density = lam / norm
        p = delta * density
        test_mass = delta * Q(1001, 1000)  # strict heavy inequality
        prefix_mass = (p - test_mass) / 2
        child_mass = (prefix_mass, test_mass, prefix_mass, 1 - p)
        parent_mass = tuple(x / density for x in child_mass[:3]) + (
            child_mass[3] * norm,)
        assert min(parent_mass) > 0 and sum(parent_mass) == 1
        assert sum(parent_mass[:3]) == delta
        assert sum(child_mass) == 1 and sum(child_mass[:3]) == p
        counts = balanced_menu(k, p)
        missed = sum(w * (1 - test_mass / p) ** j for j, w in counts)
        hit = 1 - missed
        assert test_mass > delta and hit < Q(1, 2)
        expected_gain = 2 * hit - 1
        assert expected_gain < 0
        # An integer price/feedback witness for the demand-and-label interface.
        demand = (30,) * 4
        old_remaining = (10, 20, 20, 0)
        old_price = tuple(a - b for a, b in zip(demand, old_remaining))
        price = (19, 18, 19, 19)
        child_return = (18,) * 4
        child_labels = (1,) * 4
        feedback = tuple(1 if x > y else -1 if x < y else z
                         for x, y, z in zip(child_return, price, child_labels))
        assert feedback == (-1, 1, -1, -1)
        corrected = tuple(x + z for x, z in zip(child_return, child_labels))
        corrected_max = max(a - x for a, x in zip(demand, corrected))
        assert corrected_max == 11
        assert corrected_max > old_remaining[0]
        assert all(corrected_max <= t for t in old_remaining[1:3])
        # Shifted true menu utility at threshold 10: F wins strictly at 1;
        # all other options tie outside at 0.  The forced B pivot ensures
        # gain -1 whenever F is missed, under worst-tie payment.
        utilities = tuple(a - y - 10 - 1 for a, y in zip(demand, price))
        assert utilities == (0, 1, 0, 0)
        result[k] = {"delta": qdata(delta), "boosted_band_mass": qdata(p),
            "strict_test_mass": qdata(test_mass), "prefix_mass": qdata(prefix_mass),
            "menu_high_counts": [[j, str(w)] for j, w in counts],
            "hit": qdata(hit), "expected_gain": qdata(expected_gain),
            "parent_mass": list(map(str, parent_mass)),
            "old_price": old_price, "price": price,
            "child_return": child_return, "feedback": feedback,
            "corrected_max": corrected_max}
    return result


def two_sided_order_statistics():
    checked = 0
    for r in range(1, 34, 2):
        values = tuple(range(r))
        m = (r + 1) // 2
        for numerator in range(-2, 2 * r + 2):
            p = Q(numerator, 2)
            plus = sum(x <= p for x in values)
            minus = sum(x >= p for x in values)
            assert plus + minus <= r + 1
            assert min(plus, minus) <= m
            assert plus * minus <= m * m
            checked += 1
    # A common schedule of biased quantiles cannot improve both signs'
    # geometric mean failure quotas.  No adaptivity claim is made here.
    schedules = 0
    for choices in product(range(1, 10), repeat=4):
        plus = minus = Q(1)
        for q in choices:
            plus *= Q(q, 10)
            minus *= 1 - Q(q, 10)
        assert plus * minus <= Q(1, 4) ** 4
        assert min(plus, minus) <= Q(1, 2) ** 4
        schedules += 1
    return {"scalar_cases": checked, "fixed_schedules": schedules}


def arbitrary_menu_prefix_bound():
    """An averaging obstruction applies even to arbitrarily correlated menus.

    The forced pivot lies in a prefix of mass 1/1000.  Choose a test uniformly
    among all L-subsets of 1000 equal outside atoms.  For any menu with at
    most k distinct outside atoms, its average hit is bounded by the exact
    hypergeometric formula.  Therefore some test has at most that hit.
    """
    n, prefix = 1000, Q(1, 1000)
    out = 1 - prefix
    reports = {}
    for k in (5, 6):
        delta = phase_parameters(k)[0].delta
        raw = delta * n / out
        size = raw.numerator // raw.denominator + 1
        mass = out * Q(size, n)
        bound = 1 - Q(comb(n - k, size), comb(n, size))
        equivalent = 1 - Q(comb(n - size, k), comb(n, k))
        seven_target = 1 - (1 - delta) ** (k + 1)
        assert mass > delta and bound == equivalent < seven_target
        # Repetitions and slots inside the forced-pivot prefix only reduce
        # the number of sampled outside atoms and hence the average hit.
        for distinct in range(k + 1):
            assert 1 - Q(comb(n - distinct, size), comb(n, size)) <= bound
        reports[k] = {"outside_atoms": n, "prefix_mass": str(prefix),
            "test_size": size, "test_mass": qdata(mass),
            "arbitrary_k_menu_average_hit_upper": qdata(bound),
            "claimed_k_plus_one_target": qdata(seven_target)}
    return reports


def cash_average_obstruction():
    # Same fixed reference distribution at two successive settled probes.
    eta = Q(1, 16)
    first, second = (1 + eta, 1 - eta), (1 - eta, 1 + eta)
    initial = (Q(1), Q(1))
    after_first = tuple(w * a for w, a in zip(initial, first))
    after_second = tuple(w * b for w, b in zip(after_first, second))
    assert sum(after_first) == sum(initial)
    assert sum(after_second) < sum(after_first)
    assert sum(first) / 2 == sum(second) / 2 == 1
    mean_product = sum(after_second) / 2
    assert mean_product == 1 - eta ** 2 < 1
    # Repeating the first contract has the opposite problem: it overspends.
    repeated = tuple(w * a for w, a in zip(after_first, first))
    assert sum(repeated) - sum(after_first) == 2 * eta ** 2
    return {"eta": str(eta), "arithmetic_mean_each_multiplier": 1,
            "mean_product": str(mean_product),
            "repeat_cash_excess": str(sum(repeated) - sum(after_first)),
            "scope": "settled diagonal cash interface, not a canonical LP run"}


def clocks_and_stationary_mixtures():
    rates = {k: phase_parameters(k)[0].exponent for k in (5, 6)}
    current = {m: schedule(m, rates)["total"] for m in ("mixed", "market_bits")}
    assert current == {"mixed": "42.173011001", "market_bits": "42.224235988"}
    barrier = Q(457, 16)
    mixed_template_floor = 13 + barrier
    possible_gain = Q(current["mixed"]) - mixed_template_floor
    assert possible_gain == Q("0.610511001") < 1
    # For any nonnegative quota mixture, a_i > barrier and sum(q_i/a_i)>1
    # imply sum(q_i)>barrier.  Check representative exact schedules; the
    # general proof is termwise q_i/a_i <= q_i/barrier.
    mixtures = 0
    for q5 in range(33):
        for q6 in range(33):
            credit = Q(q5) / rates[5] + Q(q6) / rates[6]
            assert credit <= Q(q5 + q6) / barrier
            if credit > 1:
                assert q5 + q6 > barrier
            mixtures += 1
    return {"baseline_general": current, "stationary_template_rate_floor": str(barrier),
            "same_backend_mixed_template_floor": str(mixed_template_floor),
            "maximum_possible_mixed_gain_inside_template": str(possible_gain),
            "exact_mixtures": mixtures,
            "new_unconditional_selector_improvement": 0}


def checks():
    return {"full_band_positive_lemma": full_band_check(),
            "failed_prefix_obstruction": prefix_obstruction(),
            "arbitrary_correlated_menu_prefix_obstruction": arbitrary_menu_prefix_bound(),
            "two_sided_order_statistics": two_sided_order_statistics(),
            "log_average_cash_obstruction": cash_average_obstruction(),
            "clocks": clocks_and_stationary_mixtures()}


if __name__ == "__main__":
    result = checks()
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if "--write" in sys.argv:
        Path(__file__).with_suffix(".json").write_text(text)
    print(text, end="")
