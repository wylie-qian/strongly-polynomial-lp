"""Recheck both general clocks and the two transcript-dependent schedules."""

from collections import Counter
from fractions import Fraction as Q
from math import ceil
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage27.rates import BASE, FLOW_SLACK, decimal9
from research.stage28.tree import lower_log, upper_log
from research.stage31.rates import strict_quota
from research.stage32.rates import schedule
from research.stage32.transfer import phase_parameters


def check_tree():
    # One full root and one entirely full path coexist with frequent early leaves.
    paths = []
    def grow(depth, special, product_so_far, short):
        if depth == 5:
            paths.append((product_so_far,short))
            return
        count = 5 if special else 3
        for j in range(count):
            grow(depth+1,special and j==0,product_so_far*count,short+(count==3))
    grow(0,True,1,0)
    leaves = len(paths)
    fast = sum(n for _,n in paths)
    assert sum(Q(1,k) for k,_ in paths) == 1
    assert 7*fast >= 4*leaves*5 and min(n for _,n in paths) == 0
    assert leaves**7 <= (5**3 * 3**4)**5
    return {'leaves':leaves,'short_leaf_ancestor_pairs':fast,'all_pairs':5*leaves,
            'short_ancestors_per_leaf':dict(Counter(n for _,n in paths))}


def support_schedule(alpha, rates):
    # The market still has N physical goods. Only the required leaf credit is smaller.
    six, five = rates[6], rates[5]
    q = strict_quota(alpha*six)
    p = strict_quota(six*(alpha-1/five))
    assert q/six > alpha and p/six+1/five > alpha and p>0
    for allotment in (q,p,Q(1)):
        count = ceil(64*allotment/FLOW_SLACK)
        assert 64*allotment/count <= FLOW_SLACK
    return {'mixed':decimal9(max(Q(89,4),6+q+7+FLOW_SLACK)),
            'market_bits':decimal9(max(Q(89,4),6+p+8+FLOW_SLACK,6+p+1+7+FLOW_SLACK)),
            'mixed_six':decimal9(q),'bit_six':decimal9(p),'bit_five':'1'}


def checks():
    before = {'mixed':Q('42.173011001'),'market_bits':Q('42.224235988')}
    general_rates, conditional_rates = {}, {}
    for k in (6,5):
        tree, *_ = phase_parameters(k)
        g = tree.boost_root/(1+(tree.boost_root**2-1)*tree.delta)
        r = tree.fanout
        m = r//2+1
        bound = (3*upper_log(r)+4*upper_log(m))/(7*lower_log(g))
        rate = Q(ceil(100_000*bound),100_000)
        assert 1<g and 3*upper_log(r)+4*upper_log(m)<7*rate*lower_log(g)
        general_rates[k],conditional_rates[k] = tree.exponent,rate
    general, early = {}, {}
    for model,previous in before.items():
        general[model] = schedule(model,general_rates)
        actual = Q(general[model]['total'])
        assert actual == previous
        general[model].update(per_epoch_roots=4,
             per_epoch_quotes=decimal9(4+Q(general[model]['ordinary_quotes_per_root'])),
             adjacent_improvement=decimal9(previous-actual),since_stage24=decimal9(BASE[model]-actual))
        early[model] = schedule(model,conditional_rates)
        assert previous-Q(early[model]['total'])>1
    return {'general':general,'early_ancestor_frequency':early,
            'early_tree_rate':{k:str(v) for k,v in conditional_rates.items()},
            'small_witnesses':{str(a):support_schedule(a,general_rates) for a in (Q(24,25),Q(1,2))},
            'kraft_example':check_tree(),'peak_per_quote':'20.25','all_sync':'22.25',
            'consecutive_below_one':2,'new_general_improvement':False,
            'merge_threshold_reached':any(Q(v['since_stage24'])>10 for v in general.values())}


if __name__ == '__main__':
    print(json.dumps(checks(),sort_keys=True))
