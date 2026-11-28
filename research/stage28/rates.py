"""Compare certified deterministic schedules using the same prefix accounting."""

from fractions import Fraction as F
from math import ceil, floor
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage27.rates import BASE, FLOW_SLACK, UNIT, decimal9, schedule
from research.stage28.clip import TREES_WITH_CLIPPING
from research.stage28.tree import TREES


PREVIOUS = {'mixed': F('44.517903778'), 'market_bits': F('44.793423541')}
EARLY = {'mixed': F('49.528231'), 'market_bits': F('49.538342')}
CLIPPED_SLOTS = {'mixed': (7,), 'market_bits': (7, 5)}
FINITE_DIFFERENCE_SLOTS = {'mixed': (6,), 'market_bits': (6, 5)}


def combined_rates():
    trees = {**TREES, **{k: sample.tree for k, sample in TREES_WITH_CLIPPING.items()}}
    assert all(trees[k].decay <= trees[k+1].decay for k in (4,5,6))
    return {k: p.exponent for k, p in trees.items()}


def sparse_schedule(model, slots, rates):
    first = rates[slots[0]]*(1-sum(1/rates[k] for k in slots[1:]))
    quotas = (F(floor(UNIT*first)+1, UNIT), *(F(1) for _ in slots[1:]))
    credit = sum(q/rates[k] for k,q in zip(slots, quotas))
    assert credit > 1
    prefix = F(4)
    peak, total = F(81,4), F(89,4)
    rows = []
    for k, q in zip(slots, quotas, strict=True):
        count = ceil((k+1)*q/FLOW_SLACK)
        ell = q/count
        pairs = ceil(F(k-1,2)) + 1
        half = ceil(F(k+1,2))
        sparse = {7: F('7.9'), 6: F('6.8'), 5: F('5.8'), 4: F('5.8')}[k]
        scan = k+1+k*ell
        if model == 'mixed':
            ceiling = max(k+1, ceil(sparse)) + FLOW_SLACK
            market = max(sparse, scan, pairs+2, k+FLOW_SLACK, F(5))
        else:
            ceiling = max(k+1, ceil(sparse), 4+pairs, 5+half) + FLOW_SLACK
            market = max(sparse, scan, 4+pairs+FLOW_SLACK, k+FLOW_SLACK,
                         6+2*ell, 5+half+half*ell)
        assert market <= ceiling
        prefix += q
        total = max(total, 2+prefix+ceiling, 2+prefix+8)
        peak = max(peak, ceiling, 8)
        rows.append({'slots': k, 'blocks': count, 'quota': decimal9(q),
                     'market_per_quote': decimal9(ceiling),
                     'cost_through_segment': decimal9(2+prefix+ceiling)})
    return {'credit': str(credit), 'complete_searches_per_epoch': 4,
            'quotes_per_epoch': decimal9(prefix), 'total': decimal9(total),
            'including_restart_per_quote': decimal9(peak), 'rows': rows}


def checks():
    from research.stage28.threshold import PARAMETERS

    clipped = combined_rates()
    rates = {**clipped, **{k: entry[0].exponent for k, entry in PARAMETERS.items()}}
    results = {}
    for model, slots in FINITE_DIFFERENCE_SLOTS.items():
        prior_slots = (7,6) if model == 'mixed' else (7,6,5,4)
        prior_market = schedule(model, prior_slots, clipped)
        sparse_only = sparse_schedule(model, CLIPPED_SLOTS[model], clipped)
        best = sparse_schedule(model, slots, rates)
        total = F(best['total'])
        assert total + 1 < PREVIOUS[model] and F(best['including_restart_per_quote']) < 23
        assert total < F(sparse_only['total']) < F(prior_market['total'])
        results[model] = {'deterministic': best,
                          'clipped_tree_previous_market': prior_market['total'],
                          'clipped_tree_sparse_market': sparse_only['total'],
                          'drop_since_stage27': decimal9(PREVIOUS[model]-total),
                          'drop_since_stage24': decimal9(BASE[model]-total),
                          'drop_from_wrong_side_baseline': decimal9(EARLY[model]-total)}
    return {'general': results,
            'models_improved_by_at_least_one': [name for name, row in results.items()
                                                if F(row['drop_since_stage27']) >= 1],
            'formal_library_sync_threshold_crossed': any(F(row['drop_since_stage24']) > 10
                                                         for row in results.values())}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
