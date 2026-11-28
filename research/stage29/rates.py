"""Verify the six-slot quotas and keep conditional prices separate from general bounds."""

from fractions import Fraction as F
import json
from math import ceil, floor
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage27.rates import BASE, FLOW_SLACK, UNIT, decimal9
from research.stage28.rates import EARLY, sparse_schedule
from research.stage28.threshold import PARAMETERS as PREVIOUS_TREE
from research.stage29.pay import PARAMETERS, certify


PREVIOUS = {'mixed': F('43.381000001'), 'market_bits': F('43.435514275')}


def six_slot(model, exponent, demand_bits=4, normal=8, periods=2):
    quota = F(floor(UNIT * exponent) + 1, UNIT)
    blocks = ceil(7 * quota / FLOW_SLACK)
    ell = quota / blocks
    assert quota > exponent and 7*ell <= FLOW_SLACK
    scan = 7+6*ell
    terms = {'short_sparse_selection': F('6.8'), 'accounts_and_history': scan,
             'read_price': 1+demand_bits}
    if model == 'market_bits':
        terms.update(wide_integer_flow=4+demand_bits+FLOW_SLACK,
                     half_sum_rank_table=4+demand_bits+4*ell,
                     endpoint_table=2+demand_bits+2*ell)
    else:
        assert model == 'mixed'
        terms.update(goods_graph=6, scalar_integer_flow=6+FLOW_SLACK)
    market = (max(7, 4+demand_bits) if model == 'market_bits' else 7) + FLOW_SLACK
    assert all(value <= market for value in terms.values())
    quotes = demand_bits + quota
    ordinary = periods + quotes + max(market, normal)
    total = max(ordinary, F(89, 4))
    peak = max(market, normal, F(81, 4))
    assert peak < 23
    return {'total': decimal9(total), 'peak_per_quote': decimal9(peak),
            'complete_searches_per_period_exponent': demand_bits, 'periods_exponent': periods,
            'quotes_per_period': decimal9(quotes), 'normal_calibration_exponent': decimal9(F(normal)),
            'market_ceiling': decimal9(market), 'market_components': {k:str(v) for k,v in terms.items()},
            'ordinary_prefix_total': decimal9(ordinary), 'total_rebuild_exponent': '22.25',
            'six_slot_blocks': blocks, 'quota': decimal9(quota),
            'strict_credit': str(quota/exponent), 'local_quota': str(ell)}


def checks():
    tree, alpha, gamma = PARAMETERS[6]
    certificate = certify(tree, alpha, gamma)
    exponent = tree.exponent
    rates = {k: p[0].exponent for k,p in PARAMETERS.items()}
    results, special = {}, {}
    for model, old_slots in (('mixed', (6,)), ('market_bits', (6,5))):
        general = six_slot(model, exponent)
        geometry_only = six_slot(model, PREVIOUS_TREE[6][0].exponent)
        tree_only = sparse_schedule(model, old_slots, rates)
        value = F(general['total'])
        assert value <= F(geometry_only['total']) <= PREVIOUS[model]
        assert value <= F(tree_only['total']) <= PREVIOUS[model]
        results[model] = {'general': general, 'previous': decimal9(PREVIOUS[model]),
                          'tree_only_previous_geometry': tree_only['total'],
                          'new_geometry_previous_tree': geometry_only['total'],
                          'drop_from_stage28': decimal9(PREVIOUS[model]-value),
                          'drop_from_stage24': decimal9(BASE[model]-value),
                          'drop_from_initial_fourth_power': decimal9(EARLY[model]-value)}
        # These paths require the separate sufficient conditions in epoch.md
        # or calibration.md for the original LP; neither is a general estimate.
        special[model] = {
            'separated_scales_restarts': six_slot(model, exponent, 2, 7, 2)['total'],
            'stable_separated_scales': six_slot(model, exponent, 2, 7, 1)['total'],
            'at_most_one_in_N_quotes_needs_slow_calibration':
                six_slot(model, exponent, 4, 7+FLOW_SLACK)['total']}
    return {'general': results, 'conditional': special, 'certified_six_slot_fanout': certificate['fanout'],
            'one_power_improvement': {m: F(r['drop_from_stage28']) >= 1 for m,r in results.items()},
            'cumulative_ten_power_sync_from_stage24': any(F(r['drop_from_stage24']) > 10
                                                            for r in results.values())}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
