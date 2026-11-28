"""Endpoint certificates for replaying paid market periods."""

from fractions import Fraction as Q
from itertools import product
import json
from math import ceil
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import menu_gain, weighted_leaf
from research.stage27.rates import FLOW_SLACK
from research.stage28.threshold_audit import soft_labels
from research.stage28.tree import FEE, lower_log, upper_log
from research.stage29.pay import feedback
from research.stage31.decoder import LayeredMotherChart
from research.stage31.funding import phase_certificate
from research.stage32.rates import schedule
from research.stage32.transfer import phase_parameters


DRIFT = Q(1, 2**26)
REPLAY_FEE = Q(1, 2**24)


def chord(lower, upper, last, step):
    """Nonnegative endpoint coefficients matching both extreme multipliers."""
    assert 0 < lower < upper and 0 <= step <= last and last > 0
    beta = (upper**step-lower**step)/(upper**last-lower**last)
    alpha = lower**step-beta*lower**last
    assert min(alpha, beta) >= 0
    assert alpha+beta*upper**last == upper**step
    return alpha, beta


def check_chord():
    factors = (Q(1, 4), Q(1, 2), Q(2, 3), Q(1), Q(4, 3), Q(3, 2), Q(4))
    comparisons = 0
    for lo, x, hi, last in product(factors, factors, factors, range(1, 10)):
        if not lo <= x <= hi or lo == hi:
            continue
        for step in range(last+1):
            alpha, beta = chord(lo, hi, last, step)
            assert x**step >= alpha+beta*x**last
            comparisons += 1
    return comparisons


def payout(menus, weights, price, vector):
    return sum(w*menu_gain(h, options, price, vector)
               for (h, options),w in zip(menus,weights,strict=True))


def clears(menus, weights, price):
    return all(payout(menus, weights, price, direction) <= 0
               for direction in product((-1,1),repeat=len(price)))


def quote(menus, cash, goods=1):
    price, before = circulation_price([(h,w,options)
                                       for (h,options),w in zip(menus,cash,strict=True)], goods)
    assert before == sum(w*max(0,*(b-h*price[i] for i,b in options))
                         for (h,options),w in zip(menus,cash,strict=True))
    assert clears(menus, cash, price)
    return price


def genuine_two_quote_period(side):
    """Full refunds, two alternating prices, and exact stationary period factors."""
    menus = ((side, ((0,1),)), (-side, ((0,1),)))
    eta, investment = Q(1, 16), Q(1, 4)
    stake = (1-investment)*eta
    plus, minus = 1+stake*(1-FEE),1-stake*(1+FEE)
    period = plus*minus
    assert 0 < minus < 1 < plus and period < 1 and plus > (1+stake)*minus
    opening = (Q(1), 1+stake)
    chart = LayeredMotherChart(((Q(1), Q(side)),), (0,))
    previous_prices = ((0,0),(0,0))

    def single(cash):
        price = (quote(menus, tuple(stake*w for w in cash))[0],0)
        assert clears(menus, tuple(stake*w for w in cash), price)
        leaf = weighted_leaf((*previous_prices, price), (Q(4),)*3)
        assert leaf == (0,0)
        labels, _ = soft_labels(chart, leaf)
        assert labels == (side,side)
        v = feedback(price, leaf, labels)
        sent = tuple(investment*w for w in cash)
        parked = tuple(w-s for w,s in zip(cash,sent,strict=True))
        gains = tuple(menu_gain(h, opts, price, v) for h,opts in menus)
        funds = tuple(w*(1+eta*(g-FEE))+back
                      for w,g,back in zip(parked,gains,sent,strict=True))
        assert min(funds) > 0 and sum(funds) <= sum(cash)
        return price, leaf, funds

    def run_period(cash):
        y0, x0, mid = single(cash)
        y1, x1, end = single(mid)
        assert (y0,y1) == ((-side,0),(side,0)) and x0 == x1
        return end

    count = 9
    first = run_period(opening)
    assert first == tuple(period*w for w in opening)
    last_opening = tuple(period**(count-1)*w for w in opening)
    combined = run_period(last_opening)
    assert combined == tuple(period**count*w for w in opening)
    actual = opening
    for _ in range(count):
        actual = run_period(actual)
    assert actual == combined
    return {'side': side, 'logical_quotes': 2*count,
            'endpoint_quotes': 4, 'cash_agrees_exactly': True}


def strict_middle_counterexample():
    # The strict positive menu is in the middle tier. The two other strict
    # menus vote negatively in direction +, and the ties give endpoint slack.
    menus = ((1, ((0,1),)), (-1, ((0,1),)), (-1, ((0,1),)),
             (1, ((0,0),)), (-1, ((0,0),)))
    opening = (Q(40),Q(21),Q(19),Q(1,10),Q(1,10))
    factor = (Q(1),Q(9,10),Q(11,10),Q(1),Q(1))
    states = [tuple(w*t**j for w,t in zip(opening,factor,strict=True)) for j in range(3)]
    assert quote(menus,states[0]) == quote(menus,states[2]) == (0,)
    assert quote(menus,states[1]) == (1,)
    excess = payout(menus,states[1],(0,),(1,))
    assert excess == Q(1,10) and not clears(menus,states[1],(0,))
    return {'endpoint_price': 0, 'middle_price': 1, 'middle_excess': str(excess)}


def independent_parallel_counterexample():
    menus = ((1, ((0,1),)), (-1, ((0,1),)))
    opening = (Q(1),Q(1))
    assert clears(menus,opening,(0,))
    stake = Q(3, 64)
    direction = (1,)
    gains = tuple(menu_gain(h,opts,(0,),direction) for h,opts in menus)
    factors = tuple(1+stake*(g-FEE) for g in gains)
    copies = 3
    parallel = tuple(sum(w*m/copies for _ in range(copies))
                     for w,m in zip(opening,factors,strict=True))
    fake_reuse = tuple(w*m**copies for w,m in zip(opening,factors,strict=True))
    assert sum(parallel) < sum(opening) < sum(fake_reuse)
    assert not clears(menus,parallel,(0,))
    return {'copies': copies, 'false_compound_excess_lower': float(sum(fake_reuse)-sum(opening))}


def drift_certificate():
    """Verify a large multiplier with small absolute exposure, and fund the fee."""
    assert (FEE+DRIFT)/(1-DRIFT) < REPLAY_FEE
    source_cash = (Q(1), Q(1, 2**60))
    multiplier = (Q(1), Q(256))
    count = 5
    total = sum(source_cash)
    observed = max(sum(w*abs(a**j-1) for w,a in zip(source_cash,multiplier,strict=True))
                   for j in range(count))
    assert observed <= DRIFT*total

    margins = {}
    for k in (6,5):
        tree, alpha, gamma, theta, eta, active = phase_parameters(k)
        cap, reserve, hit, miss, _ = phase_certificate(tree,alpha,gamma,theta)
        rho, r = tree.decay, tree.fanout
        bad = [lower_log(1-v) for v in eta]
        cash = [h*lower_log(1+v)+(1-h)*b for h,v,b in zip(hit,eta,bad,strict=True)]
        parked = [p/2+lower_log(1-c)-REPLAY_FEE for p,c in zip(cash,active,strict=True)]
        future = [tree.investment(d)*tree.floor(d-1)/tree.base(d) for d in (2,3)]
        idle = reserve*(lower_log(future[0])+rho/(1-rho)*lower_log(future[1]))
        entered = lower_log(tree.investment(1)/tree.base(1))
        heavy = r*parked[0]+idle+entered-cap*max(s-b for s,b in zip(cash,bad,strict=True))
        light = min(r*parked[min(j+1,len(cash)-1)]+idle+
                    lower_log(c/((1-c)*(1+v)))-cap*(s-h*b)
                    for j,(c,v,s,h,b) in enumerate(zip(active,eta,cash,miss,bad,strict=True)))
        root = parked[-1]+reserve*(lower_log(tree.base(1))+rho*lower_log(tree.base(2))
                                   +rho**2/(1-rho)*lower_log(tree.base(3)))
        assert min(heavy,light,root)>0
        margins[k] = {'heavy':float(heavy),'light':float(light),'root':float(root)}
    return {'fee':str(REPLAY_FEE),'drift_budget':str(DRIFT),'large_multiplier':256,
            'copies':count,'observed_drift':float(observed/total),'cash_margins':margins}


def conditional_clocks():
    rates = {6: Q('28.05511'), 5: Q('29.46115')}
    ordinary = {}
    for k in (6,5):
        tree, *_ = phase_parameters(k)
        z, d, r = tree.boost_root,tree.delta,tree.fanout
        growth = z/(1+(z*z-1)*d)
        u = ceil(Q(r,3))
        assert (2*u)**2 > r and upper_log(2*u) < rates[k]*lower_log(growth)
        ordinary[k] = {'logical_fanout':r,'attempted_periods':u,
                       'effective_fanout':2*u,'rate_upper':str(rates[k])}
    previous = {'mixed':Q('42.173011001'),'market_bits':Q('42.224235988')}
    clocks = {}
    for model,before in previous.items():
        plan = schedule(model,rates)
        assert before-Q(plan['total'])>1
        for segment in plan['segments']:
            assert 64*Q(segment['exponent_per_block']) <= FLOW_SLACK
            segment['blocks_with_logical_history'] = 2*segment['blocks']
        clocks[model] = plan
    return ordinary,clocks


def nested_ratio_bounds(periods):
    lower, upper = Q(1), Q(1)
    for ratio, copies in periods:
        assert 0 < ratio and copies > 0
        end = ratio**(copies-1)
        lower *= min(1,end)
        upper *= max(1,end)
    return lower,upper


def common_partition():
    periods = ((Q(3,4),4), (Q(5,3),3), (Q(9,10),5))
    lo,hi = nested_ratio_bounds(periods)
    examples = []
    for indices in product(*(range(b) for _,b in periods)):
        ratio = Q(1)
        for (a,_),j in zip(periods,indices,strict=True):
            ratio *= a**j
        examples.append(ratio)
    assert (lo,hi) == (min(examples),max(examples))
    # Fixed per-event cash by the two classes realizes a line segment.
    # Strong anchors keep the same exact clearing at both endpoints.
    menus = ((1,((0,1),)),(-1,((0,1),)),(1,((0,0),)),(-1,((0,0),)))
    for ratio in (lo,hi,*examples):
        assert quote(menus,(ratio,Q(1),10*ratio,Q(10))) == (0,)
    rates = {6:Q('27.26190'),5:Q('28.54758')}
    for k in rates:
        tree,*_ = phase_parameters(k)
        z,d,r = tree.boost_root,tree.delta,tree.fanout
        growth = z/(1+(z*z-1)*d)
        assert upper_log(ceil(Q(r,2))) < rates[k]*lower_log(growth)
        assert ceil(Q(r,2))**2 > r
    schedules = {model:schedule(model,rates)['total'] for model in ('mixed','market_bits')}
    assert Q('42.173011001')-Q(schedules['mixed'])>Q('1.91')
    assert Q('42.224235988')-Q(schedules['market_bits'])>Q('1.91')
    return {'nested_combinations':len(examples),
            'tree_rates':{k:str(rate) for k,rate in rates.items()},'totals':schedules}


def checks():
    ordinary, clocks = conditional_clocks()
    return {'rational_chords':check_chord(),
            'genuine_periods':[genuine_two_quote_period(h) for h in (1,-1)],
            'three_strict_tiers':strict_middle_counterexample(),
            'simultaneous_funding':independent_parallel_counterexample(),
            'drift':drift_certificate(),
            'common_partition':common_partition(),
            'ordinary':ordinary,'conditional_clocks':clocks}


if __name__ == '__main__':
    print(json.dumps(checks(),sort_keys=True))
