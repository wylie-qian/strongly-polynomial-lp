"""Exact rate and prefix ledgers for rejection-only coverage and the general fallback."""
from fractions import Fraction as Q
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage27.rates import BASE, FLOW_SLACK, decimal9
from research.stage31.rates import strict_quota
from research.stage32.rates import schedule
from research.stage32.transfer import phase_parameters

MODELS = ('mixed', 'market_bits')
RATE = {k:phase_parameters(k)[0].exponent for k in (5,6)}
GENERAL = {'mixed':Q('42.173011001'),'market_bits':Q('42.224235988')}
FIRST_FOUR = {'mixed':Q('49.528231'),'market_bits':Q('49.538342')}


def covered(alpha, beta):
    """One fixed fractional cover per actual epoch; an allowance of the same order for exceptions."""
    six, five = RATE[6], RATE[5]
    qm = strict_quota(alpha*six)
    qb = strict_quota(six*(alpha-1/five))
    assert qb > 0 and qm/six > alpha and qb/six+1/five > alpha
    roots = 6+beta
    # Prefixes carry different ordinary prices. The conservative O(N^8) verifier runs once per root.
    return {'mixed':decimal9(max(Q(89,4),roots+8,roots+qm+7+FLOW_SLACK)),
            'market_bits':decimal9(max(Q(89,4),roots+8,roots+qb+8+FLOW_SLACK,
                                       roots+qb+1+7+FLOW_SLACK)),
            'root_exponent_per_epoch':str(4+beta),'global_root_exponent':str(roots),
            'mixed_six':decimal9(qm),'bit_six':decimal9(qb),'bit_five':'1'}


def checks():
    general = {}
    for model in MODELS:
        full = schedule(model, RATE)
        actual = Q(full['total'])
        assert GENERAL[model] == actual and Q(covered(Q(1),Q(0))[model]) == actual
        general[model] = {'total':full['total'],'epoch_roots':4,'global_roots':6,
            'epoch_physical_quotes':decimal9(4+Q(full['ordinary_quotes_per_root'])),
            'gain_from_first_stage24_fourth_power':decimal9(FIRST_FOUR[model]-actual),
            'gain_from_stage24_close':decimal9(BASE[model]-actual),'gain_this_round':0}
    modest = covered(Q(24,25),Q(1,10))
    assert (modest['mixed'],modest['market_bits']) == ('41.106090601','41.157315588')
    assert all(GENERAL[m]-Q(modest[m]) == Q('1.066920400') for m in MODELS)
    smaller = covered(Q(1,2),Q(1))
    assert (smaller['mixed'],smaller['market_bits']) == ('28.586506001','28.637730988')
    assert max(BASE[m]-GENERAL[m] for m in MODELS) < 10
    return {'general':general,'three_edit_conditional':modest,
            'half_size_conditional':smaller,'general_sequential_below_one':[32,33,34],
            'per_quote_peak':'20.25','all_synchronous_rebuilds':'22.25',
            'deterministic_balanced_dense_lower_bound':2,'library_merge_threshold_met':False}


if __name__ == '__main__':
    print(json.dumps(checks(),sort_keys=True))
