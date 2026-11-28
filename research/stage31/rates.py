"""Charge each executed prefix, using a six-slot head and an optional five-slot tail."""

from dataclasses import asdict
from fractions import Fraction as F
import json
from math import ceil, floor
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage27.rates import BASE, FLOW_SLACK, UNIT, decimal9
from research.stage28.tree import dyadic
from research.stage28.rates import EARLY
from research.stage29.pay import parameters
from research.stage30.rates import ReturnTree
from research.stage31.funding import cash_certificate, phase_certificate


SIX_RATE = F(6506, 223)
FIVE_RATE = F(3543, 115)
PREVIOUS = {'mixed': F('43.274725275'), 'market_bits': F('43.274726275')}


def funded_tree(slots):
    if slots == 6:
        p = parameters(6, 41713, '8.41131286819e-16', '.865704025748', '8.4989520058e-8',
                       '.00083180298984', '.0000257431976064', '.1288270346', '1.986725828',
                       '.0348305659558', '.9312401758', SIX_RATE, '.01136593233', '.9782298639')
        second, theta = '.00000345720780292', '.02141979464'
    elif slots == 5:
        p = parameters(5, 16409, '.000617978989331', '.644842033434', '.0000384911162666',
                       '.000450199208357', '.0000752840903323', '.1528694796', '1.992228767',
                       '.0607663201163', '.8094919308', FIVE_RATE, '.04308866479', '.9770770136')
        second, theta = '.0000267542780189', '.3007104815'
    else:
        raise ValueError(slots)
    tree, alpha, gamma = p
    return ReturnTree(**asdict(tree), second_investment=dyadic(second, 48)), alpha, gamma, F(theta)


def strict_quota(rate):
    return F(floor(rate * UNIT) + 1, UNIT)


def schedule(model, calibration=7+FLOW_SLACK, revoked_power=None):
    # A fifth-power global revocation bound would save one epoch exponent.
    root_power = 6 if revoked_power is None else max(5, revoked_power)
    if model == 'mixed':
        segments = [(6, strict_quota(SIX_RATE))]
    elif model == 'market_bits':
        segments = [(6, strict_quota(SIX_RATE*(1-1/FIVE_RATE))), (5, F(1))]
    else:
        raise ValueError(model)
    credit = sum(q / {5: FIVE_RATE, 6: SIX_RATE}[k] for k, q in segments)
    assert credit > 1
    prefix, peak, total = F(0), F(81, 4), F(89, 4)
    rows = []
    for k, quota in segments:
        # Geometry forms at most four event indices in each half-path.
        # Cost N^(7+o(1)) of the rank batch absorbs its finite powers of J
        # using a sufficiently small fixed block length, as in market.md.
        # The rank proof uses Q = Õ(N^4(1+J)^4), d = Õ(N^2(1+J)^2).
        blocks = ceil(64*quota/FLOW_SLACK)
        ell = quota / blocks
        assert 64*ell <= FLOW_SLACK
        market = F(7 if model == 'mixed' or k == 5 else 8) + FLOW_SLACK
        menu_count = F(3 if k == 5 else 4)
        components = {'cash_and_history': k+1+k*ell,
                      'selection': F('5.8' if k == 5 else '6.8'),
                      'read_price': 5,
                      'rank_table': 7+6*ell if model == 'market_bits' else 6+4*ell,
                      'clearing_before_flow_slack': menu_count+4 if model == 'market_bits'
                      else 6}
        assert all(value <= market for value in components.values())
        prefix += quota
        clock = root_power + prefix + max(calibration, market)
        total = max(total, clock)
        peak = max(peak, calibration, market)
        rows.append({'slots': k, 'tree_rate': str({5: FIVE_RATE, 6: SIX_RATE}[k]),
                     'blocks': blocks, 'ell': str(ell), 'quota': decimal9(quota),
                     'market_ceiling': decimal9(market), 'prefix_total': decimal9(clock),
                     'components': {key: str(value) for key, value in components.items()}})
    assert peak < 23
    return {'total': decimal9(total), 'peak_per_quote': decimal9(peak), 'credit': str(credit),
            'complete_searches_per_epoch': 4, 'general_epochs': 2,
            'all_searches_exponent_used': root_power, 'ordinary_calibration': str(calibration),
            'quotes_per_epoch': decimal9(4+prefix), 'rebuilds_total': '22.25', 'segments': rows}


def checks():
    geometry, cash = {}, {}
    for k, minorant in ((6, F(7681, 5334)), (5, F(692, 505))):
        tree, alpha, gamma, theta = funded_tree(k)
        cash[k] = cash_certificate(tree, alpha, gamma, theta)
        _, reserve, *_ = phase_certificate(tree, alpha, gamma, theta)
        geometry[k] = tree, alpha, reserve
        rate = tree.exponent
        growth = F(cash[k]['growth'])
        assert 1 < minorant < growth
        left = tree.fanout**rate.denominator * minorant.denominator**rate.numerator
        assert left < minorant.numerator**rate.numerator
    cross = {}
    for k, p in ((6, 6), (6, 5), (5, 5)):
        tree, alpha, reserve = geometry[k]
        child, _, child_reserve = geometry[p]
        assert 0 < child.decay <= tree.decay < 1
        z, d = tree.boost_root, tree.delta
        density = z*z/(1+(z*z-1)*d)
        cap = max(density**p/alpha, density**p/(d*reserve),
                  density**(p+1)*child_reserve/(tree.decay*reserve))
        cross[f'{k}->{p}'] = floor(cap)+1
        assert cap < cross[f'{k}->{p}']
    general, targets = {}, {}
    for model, previous in PREVIOUS.items():
        report = schedule(model)
        total = F(report['total'])
        general[model] = dict(report, drop=decimal9(previous-total),
                              since_stage24=decimal9(BASE[model]-total),
                              since_first_fourth_power=decimal9(EARLY[model]-total))
        targets[model] = schedule(model, revoked_power=5)['total']
    return {'general': general, 'conditional_fifth_power_revocations': targets,
            'old_and_new_rates': {'stage30_six': '2664/91', 'six': str(SIX_RATE),
                                  'five': str(FIVE_RATE)},
            'cash': cash, 'cut_transfers': cross,
            'at_least_one_power': {k: F(v['drop']) >= 1 for k,v in general.items()},
            'ten_power_sync': any(F(v['since_stage24']) > 10 for v in general.values())}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
