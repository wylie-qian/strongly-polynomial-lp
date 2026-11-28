"""Rational certificates for finite differences and phase-dependent charging."""

from fractions import Fraction as Q
from itertools import product
import json
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.check_market_summary import circulation_price
from research.stage28.clip import (
    boosted_count, cross_block_transfers, envelope_probabilities, vanished_mass,
)
from research.stage28.tree import FEE, TREES, dyadic, lower_log, params, upper_log


def proposal(k, r, f, c1, ct, delta, z, eta, rho, a, alpha, gamma, weak, upper):
    return (params(k, r, 1, f, c1, ct, delta, z, eta, rho, a),
            Q(alpha), Q(gamma), dyadic(weak, 30), Q(upper))


PARAMETERS = {
    5: proposal(5, 23901, '.6561', '.00001760', '.00005125',
                '.15064289', '2.05394160', '.05529851', '.80871576', '31.075',
                '.06218', '.97915', '.15907558', '.604806'),
    6: proposal(6, 55921, '.6503', '.00000768', '.00002197',
                '.12872709', '2.04496343', '.03700724', '.92385072', '29.381',
                '.01804', '.9717', '.19033291', '.610140'),
    7: proposal(7, 103581, '.6413', '.00000427', '.00001194',
                '.11404036', '1.96128571', '.02734834', '.96225311', '29.425',
                '.00606', '.9657', '.22722344', '.624163'),
}


def certify(pick):
    p, alpha, gamma, weak, first_hit_upper = pick
    k, r, eta, delta, rho = p.slots, p.fanout, p.eta, p.delta, p.decay
    boost = p.boost_root**2
    normalizer = 1+(boost-1)*delta
    density = boost/normalizer
    growth = p.boost_root/normalizer
    assert 0 < delta < Q(1,2) and 0 < eta < Q(1,8)
    assert 0 < alpha < 1 and 0 < gamma < 1 and 0 < rho < 1 and 0 < weak < 1
    assert r % 2 == 1 and growth > 1 and upper_log(r) < p.exponent*lower_log(growth)

    high_mass = delta*density
    counts = boosted_count(k, high_mass, alpha)
    activation = max(w/(comb(k,j)*delta**j*(1-delta)**(k-j))
                     for j,w in enumerate(counts))
    transfer = density**(k+1)/rho
    reserve = activation/(delta*transfer)
    ordinary_hit = 1-(1-delta)**k
    midpoint_hit = 1-(1-delta/2)**k
    assert 0 < reserve and density > 1
    assert 0 < delta < min(high_mass,1-high_mass)
    assert ordinary_hit < first_hit_upper < 1
    for mass in (high_mass,1-high_mass):
        assert k*mass*lower_log(1-delta/mass) > upper_log(1-first_hit_upper)

    hit_lower = [ordinary_hit]
    hit_upper = [first_hit_upper]
    increase = gamma*transfer/density**k
    assert increase > 1
    clip, age = alpha*increase, 1
    while clip < 1:
        law = envelope_probabilities(delta, normalizer, density, age)
        loss = vanished_mass(law, k, clip, boost)
        restricted = vanished_mass(law, k-1, clip, boost)
        hit = (ordinary_hit-loss)/(1-loss)
        assert gamma <= 1-loss and 2*midpoint_hit-loss >= ordinary_hit
        assert 0 < hit <= 2*midpoint_hit-k*delta*restricted
        hit_lower.append(hit)
        hit_upper.append(min(Q(1), ordinary_hit/(1-loss)))
        age += 1
        clip *= increase
    hit_lower.append(ordinary_hit)
    hit_upper.append(ordinary_hit)

    assert p.horizon == 1 and 0 < p.tail_floor < 1
    for distance in (1,2):
        assert upper_log(p.floor(distance)) < r*lower_log(p.base(distance))
    c0, c1, ctail = (p.investment(i) for i in (0,1,2))
    assert 0 < c1 < c0 < Q(1,3) and 0 < ctail < 1
    lower_entry = c1/(1-c1)
    assert lower_entry <= c0/((1-c0)*(1+eta))
    tail_entry = ctail*p.tail_floor/p.base(2)
    assert 0 < tail_entry < 1
    offset = lower_log(lower_entry)+reserve/(1-rho)*lower_log(tail_entry)

    bad, mild = lower_log(1-eta), lower_log(1-eta*weak)
    gain, small = lower_log(1+eta), lower_log(1+eta*weak)
    charge = [min(h*gain+(1-h)*bad, h*small) for h in hit_lower]
    assert min(charge) > 0
    assert charge[0] == charge[-1] == max(charge)
    scores = [r*(e/2+lower_log(1-c0)-FEE)+offset for e in charge]
    heavy_need = transfer*(max(charge)-bad)
    assert scores[0] > heavy_need
    light_need = [
        transfer*(e-h*bad-(1-h)*mild)
        for e,h in zip(charge,hit_upper,strict=True)
    ]
    light_margins = [
        scores[min(i+1,len(scores)-1)]-need
        for i,need in enumerate(light_need)
    ]
    assert min(light_margins) > 0
    root_rate = (charge[-1]/2+lower_log(1-c0)-FEE
                 +reserve*lower_log(p.base(1))
                 +reserve*rho/(1-rho)*lower_log(p.base(2)))
    assert root_rate > 0
    return {
        'fanout': r, 'ordinary_rate_upper': str(p.exponent),
        'first_hit_upper': float(first_hit_upper),
        'light_phases_checked': age-1, 'reserve': float(reserve),
        'heavy_margin': float(scores[0]-heavy_need),
        'light_margins': [float(x) for x in light_margins],
        'root_charge_lower': float(root_rate),
    }


def payoff_audit():
    weak = Q(1,4)

    def utility(demand):
        return max(0,demand-1)*(1-weak)+max(0,demand)*weak

    comparisons = 0
    for surplus in product(range(-2,5),repeat=3):
        maximum = max(surplus)
        for feedback in product((-1,1),repeat=3):
            new = max(x-y for x,y in zip(surplus,feedback,strict=True))
            gain = utility(maximum)-utility(new)
            assert -1 <= gain <= 1
            if maximum <= 0:
                assert gain >= -weak
            if all(v == 1 for x,v in zip(surplus,feedback,strict=True) if x >= 0):
                assert gain >= (weak if maximum >= 1 else 0)
            if maximum >= 2 and all(
                v == 1 for x,v in zip(surplus,feedback,strict=True) if x >= maximum-1
            ):
                assert gain == 1
            comparisons += 1

    pool = [(1, Q(1), [(0,3),(1,1)]),
            (-1, Q(2), [(1,4),(2,1)]),
            (1, Q(1,2), [(2,2),(0,-1)])]
    split = []
    for side, wealth, menu in pool:
        split.append((side, weak*wealth, menu))
        split.append((side, (1-weak)*wealth, [(i,b-1) for i,b in menu]))
    price, minimum = circulation_price(split,3)
    assert all(Q(x).denominator == 1 for x in price)
    for feedback in product((-1,1),repeat=3):
        shifted = tuple(x+y for x,y in zip(price,feedback,strict=True))
        objective = sum(w*utility(max(b-h*shifted[i] for i,b in menu))
                        for h,w,menu in pool)
        assert minimum <= objective
    return {'menu_payoff_checks': comparisons, 'integer_market_feedbacks': 8}


def checks():
    from research.stage28.rates import PREVIOUS, sparse_schedule

    local = {k: certify(pick) for k,pick in PARAMETERS.items()}
    trees = {4:TREES[4], **{k:pick[0] for k,pick in PARAMETERS.items()}}
    assert all(trees[k].decay < trees[k+1].decay for k in (4,5,6))
    rates = {k:p.exponent for k,p in trees.items()}
    mixed = sparse_schedule('mixed', (6,), rates)
    bits = sparse_schedule('market_bits', (6,5), rates)
    assert all(PREVIOUS[model]-Q(row['total']) >= 1
               for model,row in [('mixed',mixed),('market_bits',bits)])
    cross = cross_block_transfers(trees, {k:pick[1] for k,pick in PARAMETERS.items()})
    return {'local': local, 'cross_block_transfer_upper': cross,
            'mixed': mixed, 'market_bits': bits, **payoff_audit()}


if __name__ == '__main__':
    print(json.dumps(checks(), indent=2))
