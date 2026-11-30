"""Recompute the published general ledger without crediting unclosed bridges.

The signed-tableau dispatcher is a terminating fast path.  The entropy
protocol has no proved replacement for the general tree.  Neither fact
changes the fallback's worst-case rate.  All target arithmetic is exact.
"""

from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))

from research.stage36.rates import checks as previous_checks, schedule


BASELINE = "81335fc51b199fd8709dd3b2aee9820f74ff749d"


def decimal(value):
    value = F(value)
    scaled = value * 10**9
    assert scaled.denominator == 1
    return f"{scaled.numerator // 10**9}.{scaled.numerator % 10**9:09d}"


def checks():
    # Re-run the inherited rational funding and full-prefix inequalities.
    previous = json.loads(json.dumps(previous_checks()))
    recorded = json.loads((ROOT / "research/stage36/rates.json").read_text())
    assert previous == recorded
    rates = {int(k): F(v["strict_tree_rate"])
             for k, v in previous["unchanged_funding_policies"].items()}
    target = F(30)
    general = {}
    for name, old in previous["general"].items():
        replay = schedule(name, rates)
        assert replay["total"] == old["total"]
        general[name] = {
            "total": old["total"],
            "previous_total": old["total"],
            "proved_improvement_this_round": "0.000000000",
            "gap_above_target_30": decimal(F(old["total"]) - target),
            "root_budget_exponent": replay["root_budget_exponent"],
            "ordinary_quotes_per_root": replay["ordinary_quotes_per_root"],
            "physical_quotes_over_all_epochs": replay["physical_quotes_over_all_epochs"],
            "segments": replay["segments"],
        }

    # Necessary budgets, not hypothetical algorithms.  A tree quota plus
    # root and per-quote exponents must fit under the requested total.
    template_floor = F(457, 16)
    target_rows = []
    for roots, backend in ((6, 6), (4, 6), (0, 6)):
        available = target - roots - backend
        assert available < template_floor
        target_rows.append({
            "assumed_root_exponent": roots,
            "assumed_backend_exponent_at_least": backend,
            "tree_quota_at_most_for_total_30": str(available),
            "strict_old_template_tree_floor": str(template_floor),
            "old_template_can_meet_target": False,
        })
    conditional = {str(roots): schedule("mixed", rates, roots=roots)["total"]
                   for roots in (6, 5, 4, 0)}
    assert conditional == {
        "6": "41.223940983", "5": "40.223940983",
        "4": "39.223940983", "0": "35.223940983",
    }

    inputs = (
        "research/stage32/transfer.md", "research/stage35/fanout_tightening.py",
        "research/stage36/rates.py", "research/stage36/rates.json",
        "research/stage36/calibration.md", "research/stage37/signed.py",
        "research/stage37/signed.md", "research/stage37/entropy.py",
        "research/stage37/entropy.md", "research/stage37/dispatch.py",
        "research/stage37/dispatch.md", "research/stage37/support_transport.py",
        "research/stage37/support_transport.md",
    )
    return {
        "baseline_commit": BASELINE,
        "arithmetic": "Exact rational replay; no floating point rate decisions",
        "target": "30",
        "general": general,
        "signed_fast_path": {
            "condition": "Available tableau [I|G]; every G column has at most one positive and one negative entry",
            "core_original_scalar_exponent": 3,
            "given_basis_or_fixed_greedy_elimination_scalar_exponent": 3,
            "price_search_roots_after_success": 0,
            "requires_finding_a_satisfying_basis": False,
            "applies_to_every_lp": False,
            "original_input_bit_complexity_claimed_independent_of_height": False,
        },
        "unchanged_peak_quote_including_rebuild": "20.25",
        "unchanged_all_synchronous_rebuilds": "22.25",
        "necessary_target_budgets_within_old_template": target_rows,
        "conditional_mixed_total_if_only_root_exponent_changes": conditional,
        "conditional_rows_are_proved_general_algorithms": False,
        "common_cash_transport_has_proved_general_tree_rate": False,
        "full_support_prior_has_proved_polynomial_clearing": False,
        "scope": (
            "General bounds remain the Stage36 bounds. The template floor only restricts "
            "the Stage32 fixed half-charge/per-expert transfer proof, not LP algorithms. "
            "The recognized signed class exits with original certificates. Neither local "
            "cash tests nor finite inherited analysis prefixes are hard production histories."
        ),
        "source_sha256": {p: hashlib.sha256((ROOT / p).read_bytes()).hexdigest() for p in inputs},
    }


if __name__ == "__main__":
    report = checks()
    encoded = json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    Path(__file__).with_suffix(".json").write_text(encoded)
    print(encoded, end="")
