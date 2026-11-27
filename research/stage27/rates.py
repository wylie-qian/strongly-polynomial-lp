"""Certify the local tree rates and the two clocks along every executed prefix."""

from dataclasses import replace
from fractions import Fraction as F
import json
from math import ceil, floor
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage25.charge import TREES, certify, log_bounds
from research.stage27.cash import extended_dormant_floors
from research.stage26.tree import EXPONENT as TAIL_RATE, certify_tree


FANOUT = {4: 21903, 5: 50367, 6: 141145, 7: 425123}
UNIT = 10**9
FLOW_SLACK = F(1, 10**6)
PREVIOUS = F('45.794700018')
BASE = {'mixed': F('47.545274'), 'market_bits': F('47.813998')}


def decimal9(x):
    scaled = F(x)*UNIT
    assert scaled.denominator == 1
    return f'{scaled.numerator//UNIT}.{scaled.numerator%UNIT:09}'


def certified_trees():
    rates = {}
    for k, r in FANOUT.items():
        p = replace(TREES[k], dormant_floors=extended_dormant_floors(TREES[k]))
        growth = p.boost_root / (1+(p.boost_root**2-1)*p.delta)
        rate = F(ceil(UNIT*log_bounds(r)[1]/log_bounds(growth)[0]), UNIT)
        certify(replace(p, fanout=r, exponent=rate))
        rates[k] = rate
    assert all(TREES[k-1].decay <= TREES[k].decay for k in (5, 6, 7))
    return rates


def schedule(model, slots, rates):
    # All tail quotas are one. Round the first quota upward with a strict
    # inequality even when the exact minimum lies on the nanounit grid.
    first = rates[slots[0]]*(1-sum(1/rates[k] for k in slots[1:]))
    quotas = (F(floor(UNIT*first)+1, UNIT), *(F(1) for _ in slots[1:]))
    credit = sum(q/rates[k] for k, q in zip(slots, quotas, strict=True))
    assert credit > 1
    prefix = F(4)
    total, peak = F(89, 4), F(81, 4)
    rows = []
    for k, q in zip(slots, quotas, strict=True):
        count = ceil((k+1)*q)
        if model == 'market_bits' and k == 4:
            count = max(count, ceil(3*q/FLOW_SLACK))
        ell = q/count
        scan = k+1+(k+1)*ell
        if model == 'mixed':
            clearing = k+2
            local = max(clearing, scan, F(5))
        else:
            half = ceil(F(k+1, 2))
            clearing = k+4+FLOW_SLACK
            local = max(clearing, scan, 6+2*ell, 5+half+half*ell, k+4)
        assert local == clearing
        prefix += q
        total = max(total, 2+prefix+local)
        peak = max(peak, local)
        rows.append({'slots': k, 'quota': decimal9(q), 'blocks': count,
                     'market_per_quote': decimal9(local),
                     'cost_through_segment': decimal9(2+prefix+local)})
    total = max(total, 2+prefix+8)
    assert peak < 23
    return {'credit': str(credit), 'complete_searches_per_epoch': 4,
            'quotes_per_epoch': decimal9(prefix), 'total': decimal9(total),
            'including_restart_per_quote': decimal9(peak), 'rows': rows}


def checks():
    rates = certified_trees()
    mixed = schedule('mixed', (7, 6), rates)
    bit = schedule('market_bits', (7, 6, 5, 4), rates)
    assert (mixed['quotes_per_epoch'], mixed['total']) == ('34.517903778', '44.517903778')
    assert (bit['quotes_per_epoch'], bit['total']) == ('34.793422541', '44.793423541')
    for name, bound in [('mixed', mixed), ('market_bits', bit)]:
        cost = F(bound['total'])
        assert PREVIOUS-cost >= 1
        bound['improvement_this_activation'] = decimal9(PREVIOUS-cost)
        bound['improvement_since_stage24'] = decimal9(BASE[name]-cost)
    quote_first = {name: schedule(name, (7,), rates) for name in BASE}
    tail = certify_tree()
    tail_rates = {**rates, 7: TAIL_RATE}
    conditional = {name: schedule(name, slots, tail_rates) for name, slots in
                   [('mixed', (7, 6)), ('market_bits', (7, 6, 5, 4))]}
    assert (conditional['mixed']['total'], conditional['market_bits']['total']) == (
        '43.426726767', '43.765994766')
    return {'tree_rate_upper': {k: decimal9(v) for k, v in rates.items()},
            'ordinary_fanout': FANOUT, 'mixed': mixed, 'market_bits': bit,
            'seven_slots_only': quote_first,
            'conditional_on_internal_cash_tail': {
                'required_fraction': tail['required_cash_tail_fraction'], **conditional}}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
