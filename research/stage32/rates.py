"""Rational end-to-end clocks for the physical phase policy and the prefix guard."""

from fractions import Fraction as F
from math import ceil
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage27.rates import BASE, FLOW_SLACK, decimal9
from research.stage28.tree import lower_log, upper_log
from research.stage31.rates import strict_quota
from research.stage32.transfer import phase_parameters, phase_schedules


PREVIOUS = {'mixed': F('42.174888893'), 'market_bits': F('42.227919627')}
PREFIX_RATES = {6: F('28.055'), 5: F('29.461')}


def schedule(model, rates, roots=6):
    six, five = rates[6], rates[5]
    segments = ([(6, strict_quota(six), 7)] if model == 'mixed' else
                [(6, strict_quota(six*(1-1/five)), 8), (5, F(1), 7)])
    assert model in PREVIOUS
    credit = sum(q/rates[k] for k,q,_ in segments)
    assert credit > 1
    rows = []
    prefix, total = F(0), F(89, 4)
    for k, q, market in segments:
        blocks = ceil(64*q/FLOW_SLACK)
        ell = q/blocks
        assert 64*ell <= FLOW_SLACK
        rank = 7+6*ell if model == 'market_bits' else 6+4*ell
        selection = F('5.8' if k == 5 else '6.8')
        clearing = (7 if k == 5 else 8) if model == 'market_bits' else 6
        assert max(rank, k+1+k*ell, selection, clearing, 7, 5) <= market+FLOW_SLACK
        prefix += q
        clock = roots+prefix+market+FLOW_SLACK
        total = max(total, clock)
        rows.append({'slots': k, 'quota': decimal9(q), 'blocks': blocks,
                     'exponent_per_block': str(ell), 'total_at_prefix': decimal9(clock)})
    return {'total': decimal9(total), 'root_budget_exponent': roots,
            'ordinary_quotes_per_root': decimal9(prefix), 'credit': str(credit), 'segments': rows}


def checks():
    assert F(81,4) < 23 and 2+F(81,4) == F(89,4)
    rates = {}
    prefix_cash = {}
    for k in (6, 5):
        tree, *_ = phase_parameters(k)
        rates[k] = tree.exponent
        cap = 2*tree.fanout//3
        growth = tree.boost_root / (1+(tree.boost_root**2-1)*tree.delta)
        assert upper_log(cap) < PREFIX_RATES[k]*lower_log(growth)
        assert cap >= tree.fanout//2+1
        # One fully executed node can coexist with an average below the cap.
        smallest = tree.fanout//2+1
        example = [smallest, smallest, smallest, tree.fanout]
        assert max(example) > cap and sum(example) <= len(example)*cap
        prefix_cash[k] = {'full': tree.fanout, 'cap': cap, 'tree_rate_upper': str(PREFIX_RATES[k]),
                          'level_with_one_full_node': example}
    general, fifth, fixed, early = {}, {}, {}, {}
    for key, old in PREVIOUS.items():
        report = schedule(key, rates)
        new = F(report['total'])
        assert report['total'] == phase_schedules()[key]
        general[key] = dict(report, improvement=decimal9(old-new),
                            since_stage24=decimal9(BASE[key]-new),
                            complete_roots_per_epoch_exponent=4,
                            actual_quotes_per_epoch=decimal9(4+F(report['ordinary_quotes_per_root'])))
        fifth[key] = schedule(key, rates, roots=5)['total']
        fixed[key] = schedule(key, rates, roots=4)['total']
        early[key] = schedule(key, PREFIX_RATES)
        assert old-F(early[key]['total']) > 1
    return {'general': general, 'conditional_two_thirds_cap': early, 'node_caps': prefix_cash,
            'conditional_all_searches_power_five': fifth,
            'conditional_single_system_power_four': fixed,
            'one_auxiliary_direct_grid_both_models': [decimal9(7+FLOW_SLACK+strict_quota(rates[6])+g)
                                                     for g in (1,2,3)],
            'peak_per_quote': '20.25', 'sync_all_epochs': '22.25',
            'significant_this_activation': any(F(v['improvement'])>=1 for v in general.values()),
            'merge_threshold_reached': any(F(v['since_stage24'])>10 for v in general.values())}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
