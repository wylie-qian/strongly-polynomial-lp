"""Tighten only the odd fanout of the unchanged Stage32 phase policy.

All decisions use Fraction arithmetic and the original lower_log/upper_log.
The minimum is for the fixed Stage32 sufficient cash certificate, not over
all possible payment schemes or all algorithms.  No Lean source is changed.
"""

import argparse
from dataclasses import asdict, replace
from fractions import Fraction as Q
import hashlib
import json
from math import ceil, floor
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from research.stage27.rates import FLOW_SLACK, decimal9
from research.stage28.tree import FEE, lower_log, upper_log
from research.stage31.funding import phase_certificate
from research.stage31.rates import strict_quota
from research.stage32.rates import schedule
from research.stage32.transfer import phase_crossings, phase_parameters


BASELINE = {"mixed": Q("42.173011001"), "market_bits": Q("42.224235988")}
EXPECTED_FANOUTS = {6: 39355, 5: 16067}
EXPECTED_TOTALS = {"mixed": "42.172718907", "market_bits": "42.223940983"}


def grid_text(integer, digits=15):
    sign = "-" if integer < 0 else ""
    whole, part = divmod(abs(integer), 10**digits)
    return f"{sign}{whole}.{part:0{digits}d}"


def enclosure(lower, upper=None, digits=15):
    """Outward-rounded decimal endpoints of an exact rational interval."""
    upper = lower if upper is None else upper
    assert lower <= upper
    grid = 10**digits
    low, high = floor(lower*grid), ceil(upper*grid)
    assert Q(low, grid) <= lower <= upper <= Q(high, grid)
    return {"lower": grid_text(low, digits), "upper": grid_text(high, digits)}


def fixed_parameters(tree, alpha, gamma, theta, rates, investments):
    frozen = {key: str(value) for key, value in asdict(tree).items()
              if key not in ("fanout", "exponent")}
    frozen.update(alpha=str(alpha), gamma=str(gamma), theta=str(theta),
                  payment_rates=[str(value) for value in rates],
                  active_investments=[str(value) for value in investments])
    return frozen


def affine_cash(tree, reserve, cap, lows, highs, rates, investments):
    """The very same rational charge constants as Stage32.phase_cash.

The upper affines keep its certified epsilon and bad-payoff constants fixed,
and replace only the remaining entry/principal logarithms by upper bounds.
They check that failure at the previous odd fanout is not log truncation noise.
"""
    rho = tree.decay
    future = [tree.investment(j)*tree.floor(j-1)/tree.base(j) for j in (2, 3)]
    bad = [lower_log(1-eta) for eta in rates]
    charge = [h*lower_log(1+eta)+(1-h)*b
              for h, eta, b in zip(lows, rates, bad, strict=True)]
    assert all(value > 0 for value in charge)
    first = tree.investment(1)/tree.base(1)
    entries = [c/((1-c)*(1+eta))
               for c, eta in zip(investments, rates, strict=True)]

    def affines(log):
        local = [e/2+log(1-c)-FEE
                 for e, c in zip(charge, investments, strict=True)]
        tail = reserve*(log(future[0])+rho/(1-rho)*log(future[1]))
        rows = {"heavy": (local[0], tail+log(first)-cap*max(
            e-b for e, b in zip(charge, bad, strict=True)))}
        for s, (entry, e, u, b) in enumerate(zip(entries, charge, highs, bad, strict=True)):
            rows[f"light_{s}"] = (
                local[min(s+1, len(local)-1)], tail+log(entry)-cap*(e-u*b))
        return rows, local

    lower_rows, local = affines(lower_log)
    upper_rows, _ = affines(upper_log)
    assert all(slope > 0 for slope, _ in lower_rows.values())
    for key, (slope, intercept) in lower_rows.items():
        upper_slope, upper_intercept = upper_rows[key]
        assert slope <= upper_slope and intercept <= upper_intercept
    root_slope = local[-1]+reserve*(
        lower_log(tree.base(1))+rho*lower_log(tree.base(2))
        +rho**2/(1-rho)*lower_log(tree.base(3)))
    assert root_slope > 0
    return lower_rows, upper_rows, charge, root_slope


def margin(row, fanout):
    slope, intercept = row
    return fanout*slope+intercept


def strict_rate(tree, fanout):
    growth = tree.boost_root/(1+(tree.boost_root**2-1)*tree.delta)
    assert growth > 1 and lower_log(growth) > 0
    low = lower_log(fanout)/upper_log(growth)
    high = upper_log(fanout)/lower_log(growth)
    rate = strict_quota(high)
    assert low <= high < rate
    assert upper_log(fanout) < rate*lower_log(growth)
    return rate, {"log_ratio_enclosure": enclosure(low, high),
                  "strict_upper": decimal9(rate),
                  "growth": str(growth),
                  "strict_log_margin": enclosure(rate*lower_log(growth)-upper_log(fanout))}


def tighten(slots):
    tree, alpha, gamma, theta, rates, investments = phase_parameters(slots)
    assert tree.fanout == {6: 39359, 5: 16069}[slots]
    certificate = phase_certificate(tree, alpha, gamma, theta)
    cap, reserve, lows, highs, _ = certificate
    assert len(rates) == len(investments) == len(lows) == len(highs)
    assert all(0 < eta < Q(1, 8) for eta in rates)
    assert all(0 < c < Q(1, 3) for c in investments)
    assert 0 < tree.decay < 1 and 0 < tree.first_floor <= tree.tail_floor < 1
    assert tree.investment(3) == tree.investment(4)
    assert tree.floor(2) == tree.floor(3)
    lower_rows, upper_rows, charge, root_slope = affine_cash(
        tree, reserve, cap, lows, highs, rates, investments)

    thresholds = {key: -intercept/slope
                  for key, (slope, intercept) in lower_rows.items()}
    cutoff = max(thresholds.values())
    fanout = max(3, floor(cutoff)+1)
    if fanout % 2 == 0:
        fanout += 1
    assert fanout == EXPECTED_FANOUTS[slots] and fanout <= tree.fanout
    assert fanout-2 <= cutoff < fanout
    assert all(margin(row, fanout) > 0 for row in lower_rows.values())
    previous_failures = [key for key, row in lower_rows.items()
                         if margin(row, fanout-2) <= 0]
    upper_failures = [key for key, row in upper_rows.items()
                      if margin(row, fanout-2) < 0]
    assert previous_failures and upper_failures

    new_rate, rate_record = strict_rate(tree, fanout)
    old_rate, old_rate_record = strict_rate(tree, tree.fanout)
    changed = replace(tree, fanout=fanout, exponent=new_rate)
    frozen = fixed_parameters(tree, alpha, gamma, theta, rates, investments)
    assert frozen == fixed_parameters(changed, alpha, gamma, theta, rates, investments)
    # This re-runs every geometric/phase inequality on the changed object.
    assert phase_certificate(changed, alpha, gamma, theta) == certificate
    floors = {}
    for distance in (1, 2, 3):
        c, b, f = tree.investment(distance), tree.base(distance), tree.floor(distance)
        assert 0 < c < 1 and 0 < b < 1 and 0 < f < 1
        assert b+c*(1-tree.floor(distance-1)) == 1
        assert changed.investment(distance) == c
        assert changed.base(distance) == b and changed.floor(distance) == f
        slope = lower_log(b)
        assert slope < 0
        old_margin = tree.fanout*slope-upper_log(f)
        new_margin = fanout*slope-upper_log(f)
        assert 0 < old_margin <= new_margin
        floors[distance] = {"old": enclosure(old_margin), "new": enclosure(new_margin)}

    cash_rows = {}
    for key, row in lower_rows.items():
        cash_rows[key] = {
            "positive_slope": enclosure(row[0]),
            "strict_fanout_threshold": enclosure(thresholds[key]),
            "old_fanout_lower_margin": enclosure(margin(row, tree.fanout)),
            "new_fanout_lower_margin": enclosure(margin(row, fanout)),
            "previous_odd_lower_margin": enclosure(margin(row, fanout-2)),
            "previous_odd_exact_log_upper_margin": enclosure(margin(upper_rows[key], fanout-2)),
        }
    record = {
        "old_fanout": tree.fanout, "minimum_odd_fanout": fanout,
        "branches_removed": tree.fanout-fanout,
        "fixed_parameter_sha256": hashlib.sha256(json.dumps(frozen, sort_keys=True).encode()).hexdigest(),
        "fixed_parameters": frozen,
        "maximum_strict_fanout_threshold": enclosure(cutoff),
        "limiting_rows": [key for key, value in thresholds.items() if value == cutoff],
        "previous_odd": fanout-2, "previous_odd_failed_lower_rows": previous_failures,
        "previous_odd_negative_exact_log_upper_rows": upper_failures,
        "cash_rows": cash_rows, "floor_margins": floors,
        "root_slope_unchanged": enclosure(root_slope),
        "minimum_charge_unchanged": enclosure(min(charge)),
        "old_published_tree_rate": decimal9(tree.exponent),
        "old_fanout_refined_rate": old_rate_record, "new_rate": rate_record,
        "phase_certificate_identical": True,
    }
    return new_rate, old_rate, record, (changed, alpha, reserve)


def crossings(policies):
    result = {}
    for slots, child_slots in ((6, 6), (6, 5), (5, 5)):
        tree, alpha, reserve = policies[slots]
        child, _, child_reserve = policies[child_slots]
        assert 0 < child.decay <= tree.decay < 1
        z, delta, rho = tree.boost_root, tree.delta, tree.decay
        density = z*z/(1+(z*z-1)*delta)
        bound = max(density**child_slots/alpha,
                    density**child_slots/(delta*reserve),
                    density**(child_slots+1)*child_reserve/(rho*reserve))
        integer = floor(bound)+1
        assert bound < integer
        result[f"{slots}->{child_slots}"] = integer
    assert result == phase_crossings() == {"6->6": 144517, "6->5": 50980, "5->5": 13877}
    return result


def checked_schedule(model, rates):
    report = schedule(model, rates)
    assert Q(report["credit"]) > 1
    for row in report["segments"]:
        slots, ell = row["slots"], Q(row["exponent_per_block"])
        ceiling = Q(7 if model == "mixed" or slots == 5 else 8)+FLOW_SLACK
        components = {
            "cash_and_history": slots+1+slots*ell,
            "selection": Q("5.8" if slots == 5 else "6.8"),
            "price_output": Q(5),
            "rank_batch": 7+6*ell if model == "market_bits" else 6+4*ell,
            "clearing": Q((7 if slots == 5 else 8) if model == "market_bits" else 6),
            "ordinary_calibration": 7+FLOW_SLACK,
        }
        assert 64*ell <= FLOW_SLACK and max(components.values()) <= ceiling
        row["ordinary_quote_ceiling"] = decimal9(ceiling)
        row["ordinary_quote_components"] = {key: str(value) for key, value in components.items()}
    report["physical_quotes_per_epoch"] = decimal9(4+Q(report["ordinary_quotes_per_root"]))
    return report


def checks():
    rates, old_refined, phases, policies = {}, {}, {}, {}
    for slots in (6, 5):
        rates[slots], old_refined[slots], phases[slots], policies[slots] = tighten(slots)
    totals = {}
    for model, baseline in BASELINE.items():
        published = {slots: phase_parameters(slots)[0].exponent for slots in (6, 5)}
        assert Q(schedule(model, published)["total"]) == baseline
        new = checked_schedule(model, rates)
        assert new["total"] == EXPECTED_TOTALS[model]
        unchanged_fanout = checked_schedule(model, old_refined)
        old_refined_total, new_total = Q(unchanged_fanout["total"]), Q(new["total"])
        assert new_total < old_refined_total < baseline
        assert baseline-new_total < Q(1, 1000)
        totals[model] = {
            "published_baseline": decimal9(baseline),
            "same_fanout_tighter_rate_total": decimal9(old_refined_total),
            "rounding_only_improvement": decimal9(baseline-old_refined_total),
            "fanout_only_further_improvement": decimal9(old_refined_total-new_total),
            "total_improvement": decimal9(baseline-new_total),
            **new,
        }
    assert Q(81, 4) < 23 and 2+Q(81, 4) == Q(89, 4)
    return {
        "baseline_commit": "aeb415aeeae0a5c3e3c0a038810754f0240fd0d6",
        "scope": (
            "Only ordinary odd fanout and the reported strict exponent are changed. "
            "All Stage32 geometry, phase probabilities, reserves, investments, payment "
            "rates and floors are fixed. Minimality is for this fixed sufficient cash "
            "certificate; no structural exponent improvement is claimed."
        ),
        "arithmetic": "Exact fractions; original 20-term atanh lower_log/upper_log; outward decimal display only",
        "phases": phases, "cross_block_transfer_bounds_unchanged": crossings(policies),
        "general": totals,
        "complete_roots_per_epoch_exponent_unchanged": 4,
        "global_roots_and_interruptions_exponent_unchanged": 6,
        "flow_slack_unchanged": str(FLOW_SLACK),
        "cash_fee_unchanged": str(FEE),
        "peak_including_synchronous_rebuild_unchanged": "20.25",
        "all_synchronous_rebuilds_unchanged": "22.25",
        "structural_one_power_improvement": False,
        "lean_sources_changed": False,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", type=Path)
    options = parser.parse_args()
    result = checks()
    encoded = json.dumps(result, ensure_ascii=False, indent=2, sort_keys=True)+"\n"
    if options.record:
        options.record.write_text(encoded)
    print(encoded, end="")
