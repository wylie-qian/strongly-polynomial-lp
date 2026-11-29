"""Exact full-prefix ledger after online scalar calibration and one label LP.

The funding policy, fanouts, root/epoch counts, demand width and peak rebuild
are unchanged.  Only the proved ordinary mixed calibration cost is replaced,
and the already certified six-to-five slot transition is used in that model.
"""

from fractions import Fraction as F
import hashlib
import json
from math import ceil
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from research.stage27.rates import FLOW_SLACK, decimal9
from research.stage31.rates import strict_quota
from research.stage35.fanout_tightening import tighten, crossings, checked_schedule


BASELINE = {'mixed': F('42.172718907'), 'market_bits': F('42.223940983')}
EXPECTED = {'mixed': '41.223940983', 'market_bits': '42.223940983'}


def schedule(model, rates, roots=6):
    assert model in BASELINE
    mixed = model == 'mixed'
    # One unit of five-slot tail balances its cheaper ordinary quote cost.
    segments = ((6, strict_quota(rates[6]*(1-1/rates[5])), 7 if mixed else 8),
                (5, F(1), 6 if mixed else 7))
    credit = sum(q/rates[k] for k, q, _ in segments)
    assert credit > 1
    prefix, total, rows = F(0), F(89, 4), []
    for slots, quota, quote_exponent in segments:
        blocks = ceil(64*quota/FLOW_SLACK)
        ell = quota/blocks
        components = {
            'cash_and_history': slots+1+slots*ell,
            'selection': F('6.8' if slots == 6 else '5.8'),
            'price_output': F(5),
            'rank_batch': 6+4*ell if mixed else 7+6*ell,
            'clearing': F(6 if mixed else slots+2),
            'ordinary_calibration_including_symbolic_interpolation':
                (6 if mixed else 7)+FLOW_SLACK,
        }
        ceiling = quote_exponent+FLOW_SLACK
        assert 64*ell <= FLOW_SLACK
        assert all(value <= ceiling for value in components.values())
        prefix += quota
        clock = roots+prefix+ceiling
        total = max(total, clock)
        rows.append({'slots': slots, 'quota': decimal9(quota), 'blocks': blocks,
                     'exponent_per_block': str(ell),
                     'ordinary_quote_ceiling': decimal9(ceiling),
                     'ordinary_quote_components': {k: str(v) for k, v in components.items()},
                     'prefix_quote_exponent': decimal9(prefix),
                     'full_prefix_clock': decimal9(clock)})
    assert rows[0]['full_prefix_clock'] == rows[1]['full_prefix_clock']
    return {'total': decimal9(total), 'root_budget_exponent': roots,
            'credit': str(credit), 'credit_above_one': str(credit-1),
            'ordinary_quotes_per_root': decimal9(prefix),
            'physical_quotes_per_epoch': decimal9(4+prefix),
            'physical_quotes_over_all_epochs': decimal9(roots+prefix),
            'segments': rows}


def checks():
    rates, policies, fixed = {}, {}, {}
    for slots in (6, 5):
        rate, _, record, policy = tighten(slots)
        rates[slots], policies[slots] = rate, policy
        fixed[slots] = {'fanout': record['minimum_odd_fanout'],
                        'strict_tree_rate': decimal9(rate),
                        'fixed_funding_parameters_sha256': record['fixed_parameter_sha256']}
    assert rates == {6: F('29.172717906'), 5: F('30.747677812')}
    models = {}
    for model, previous in BASELINE.items():
        # Recompute the exact preceding published ledger, not just the decimal.
        assert F(checked_schedule(model, rates)['total']) == previous
        new = schedule(model, rates)
        assert new['total'] == EXPECTED[model]
        models[model] = {**new, 'previous_total': decimal9(previous),
                         'proved_total_improvement': decimal9(previous-F(new['total']))}
    assert F(models['mixed']['proved_total_improvement']) == F('0.948777924')
    assert F(models['market_bits']['proved_total_improvement']) == 0
    assert F(81, 4) < 23 and 2+F(81, 4) == F(89, 4)
    assert schedule('mixed', rates, roots=4)['total'] == '39.223940983'
    # This is a coarse obstruction only for the Stage32 fixed charging template.
    tree_template_floor = F(457, 16)
    new_coarse_floor = 6+6+tree_template_floor
    assert new_coarse_floor == F('40.5625')
    assert new_coarse_floor > 30
    inputs = ('research/stage31/decoder.md', 'research/stage32/rates.py',
              'research/stage35/fanout_tightening.py',
              'research/stage35/fanout_tightening.json',
              'research/stage36/calibration.md',
              'research/stage36/calibration_registers.py',
              'research/stage36/labels.md', 'research/stage36/labels.py')
    return {
        'baseline_commit': '2b6ba10dfa79a7be6f080a79508f6dd9d7b6c259',
        'arithmetic': 'Exact Fraction inequalities; no floating point decisions',
        'general': models, 'unchanged_funding_policies': fixed,
        'cross_block_transfer_bounds_unchanged': crossings(policies),
        'complete_roots_per_epoch_exponent_unchanged': 4,
        'global_roots_and_interruptions_exponent_unchanged': 6,
        'demand_bit_width_exponent_unchanged': 4,
        'ordinary_mixed_calibration_exponent': 6,
        'single_label_lp_bit_exponent': 5,
        'conservative_label_lp_bit_exponent_sufficient_for_main_result': 6,
        'peak_including_synchronous_rebuild_unchanged': '20.25',
        'all_synchronous_rebuilds_unchanged': '22.25',
        'conditional_no_epoch_loss_mixed': schedule('mixed', rates, roots=4)['total'],
        'conditional_global_roots_power_five_mixed': schedule('mixed', rates, roots=5)['total'],
        'fixed_charging_template_only': {
            'strict_tree_rate_floor': str(tree_template_floor),
            'new_coarse_full_floor_if_roots_6_and_backend_at_least_6':
                str(new_coarse_floor),
            'not_a_lower_bound_for_lp': True,
            'target_30_necessary_tree_quota_if_roots_6_backend_6': '18',
        },
        'source_sha256': {p: hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in inputs},
        'scope': ('The mixed improvement uses the existing exact-scalar/actual-bit model, '
                  'online allowed-operation decoding, a fresh row-top triangle, and one '
                  'coverage LP. All-short-data bit arithmetic retains the previous bound. '
                  'Fresh-prior pivot aggregation and signed root compression are not '
                  'assumed. Full algorithm complexity still includes written proofs.'),
    }


if __name__ == '__main__':
    report = checks()
    encoded = json.dumps(report, ensure_ascii=False, indent=2, sort_keys=True)+'\n'
    Path(__file__).with_suffix('.json').write_text(encoded)
    print(encoded, end='')
