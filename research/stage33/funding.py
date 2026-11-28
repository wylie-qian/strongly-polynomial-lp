"""Cash-aware ordinary transfers for the Stage 32 stratified tree."""

from dataclasses import replace
from fractions import Fraction as Q
from itertools import product
import json
from math import comb, floor
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import menu_gain
from research.stage28.clip import envelope_probabilities, product_probabilities, vanished_mass
from research.stage28.threshold_audit import soft_labels
from research.stage28.tree import FEE, dyadic, lower_log, upper_log
from research.stage31.decoder import LayeredMotherChart
from research.stage31.funding import activation_counts, endpoint_probs, phase_certificate
from research.stage32.rates import schedule
from research.stage32.transfer import phase_parameters


REGULAR_RATES = {6: Q('28.078'), 5: Q('30.022')}


def alternative_cap(amount, high, cap):
    """A conservative parent bonus from a child charge and a high-cash cap."""
    assert 0 <= high and 0 <= amount and 0 < cap
    return max(amount / cap, (2*amount-high) / cap)


def observed_tail(profile, future_upper, active_upper):
    """Upper bounds made from completed, not hypothetical, account returns."""
    assert len(active_upper) == len(profile['light_current_high'])
    assert all(value >= 0 for value in (*future_upper, *active_upper))
    v, rho = profile['reserve'], profile['rho']
    heavy = profile['future_high_factor'] * sum(
        v*rho**j*value for j,value in enumerate(future_upper))
    light = [heavy+mass*value
             for mass,value in zip(profile['light_current_high'],active_upper,strict=True)]
    return heavy, light


def pair_factors(k, p, counts):
    scale = k*(k-1)
    return (sum(w*j*(j-1) for j, w in enumerate(counts))/(scale*p*p),
            sum(w*(k-j)*(k-j-1) for j, w in enumerate(counts))/(scale*(1-p)**2),
            sum(w*j*(k-j) for j, w in enumerate(counts))/(scale*p*(1-p)))


def light_tail_at_activation(k, d, p, norm, density, cutoff, lost, counts, iid):
    """Bound the first-light high set over the entire old/new band overlap."""
    large = {(j,i) for j, i in product(range(k+1), repeat=2)
             if density**i/norm**(k-i) > cutoff*(1-lost)*counts[j]/iid[j]}

    def band_cells(overlap):
        return {(1, 1): density*overlap, (0, 1): density*(d-overlap),
                (1, 0): (p-overlap)/norm, (0, 0): (1-p-d+overlap)/norm}

    ends = [band_cells(d*s/8) for s in range(9)]
    worst = Q(0)
    for endpoints in zip(ends, ends[1:]):
        for split in range(k+1):
            masses = endpoint_probs(endpoints, split, k)
            worst = max(worst, sum(masses.get(j, 0) for j in large))
    return min(Q(1), worst/(1-lost))


def light_tail_after_history(k, d, norm, density, cutoff, beta, age, lost, boost):
    """A stop-loss upper envelope for all histories with the same light age."""
    basic = density**k/(1-lost)
    assert basic < cutoff
    threshold = beta*cutoff/basic
    if threshold >= 1:
        return Q(0)
    probabilities = product_probabilities(envelope_probabilities(d, norm, density, age), k)
    support = [boost**(-j) for j in range(len(probabilities))]
    minimum = min(value for value in support if value > threshold)
    shifts = [minimum*Q(i, 16) for i in range(1, 16)]
    shifts += [value for value in support if value < minimum]
    factor = min(sum(mass*max(Q(0), 1-shift/value)
                     for mass, value in zip(probabilities, support, strict=True))
                 / (1-shift/minimum) for shift in shifts)
    return min(Q(1), factor/(1-lost))


def sampling_profile(slots):
    tree, alpha, gamma, theta, _, _ = phase_parameters(slots)
    cap, old_reserve, lows, highs, losses = phase_certificate(tree, alpha, gamma, theta)
    reserve = 2*old_reserve
    k, d, z, rho = slots, tree.delta, tree.boost_root, tree.decay
    norm = 1+(z*z-1)*d
    density = z*z/norm
    p = density*d
    counts, iid, activation = activation_counts(k, d, p, alpha, density, theta)
    cutoff = cap/2
    assert activation/(d*reserve) == cutoff
    assert cap/z**2 < cutoff and density**k < cutoff

    # Current-light child phase, one step ahead. The independent state has no loss.
    child_losses = [*losses, Q(0), Q(0)]
    pair_low = [min(pair_factors(k, p, counts))]
    increase = gamma*cap/density**k
    for age in range(1, len(lows)-1):
        law = envelope_probabilities(d, norm, density, age)
        pair_low.append(1-vanished_mass(law, k-2, alpha*increase**age, z*z))
    pair_low.append(Q(1))
    assert min(pair_low) > 0
    dictionary = [density**2/rho, max(pair_factors(k, p, counts))*density**2/reserve,
                  density/(d*reserve)]
    dictionary += [density**2/(gap*(1-loss))
                   for gap, loss in zip(pair_low, child_losses, strict=True)]
    assert max(dictionary) < cutoff

    active_high = [light_tail_at_activation(
        k, d, p, norm, density, cutoff, losses[0], counts, iid)]
    active_high += [light_tail_after_history(
        k, d, norm, density, cutoff, alpha*increase**age, age+1, child_losses[age], z*z)
                    for age in range(1, len(lows)-1)]
    active_high.append(Q(0))
    assert all(0 <= a <= 1 for a in active_high)
    return {'cap': cap, 'cutoff': cutoff, 'reserve': reserve, 'density': density,
            'rho': rho, 'delta': d, 'alpha': alpha, 'growth': z/norm,
            'future_high_factor': p**(k+1), 'light_current_high': active_high,
            'dictionary_cap': max(dictionary), 'lows': lows, 'highs': highs}


def parameters(k):
    old, *_ = phase_parameters(k)
    if k == 6:
        r = 26455
        eta = ('.050925750638', '.051800177373', '.050821352935', '.048322283727',
               '.047469989516', '.039297280187')
        active = ('2.04832190376e-6', '1.56008415028e-10', '8.52091371863e-8',
                  '8.59120437318e-8', '8.59628825264e-8', '9.04770429959e-8')
        idle = ('.000643488219903', '.0000128077693086', '.0000406200036706',
                '3.87321986500e-8', '.684693066096')
    elif k == 5:
        r = 12783
        eta = ('.073342152414', '.076699421937', '.075578892573', '.072894530259')
        active = ('.000136939558159', '3.73413851742e-8', '4.42199040294e-9',
                  '.0000204558768542')
        idle = ('.000179201736817', '.0000444031321246', '.0000944535601785',
                '.097244974534', '.575609954810')
    else:
        raise ValueError(k)
    fees = tuple(dyadic(v, 32) for v in eta)
    investments = tuple(dyadic(v, 180) for v in active)
    c1, c2, c3, f1, ft = idle
    tree = replace(old, fanout=r, exponent=REGULAR_RATES[k], eta=fees[-1],
                   active_investment=investments[-1], initial_investment=dyadic(c1, 180),
                   second_investment=dyadic(c2, 48), tail_investment=dyadic(c3, 48),
                   first_floor=dyadic(f1, 180), tail_floor=dyadic(ft, 40))
    return tree, fees, investments


def funding_certificate(k, profile):
    tree, eta, active = parameters(k)
    cap, reserve, rho, growth = (profile[name] for name in ('cap', 'reserve', 'rho', 'growth'))
    effective = Q(14, 25)*cap
    high_fraction = Q(3, 14)
    assert alternative_cap(Q(1), high_fraction, cap) == 1/effective
    r = tree.fanout
    assert r % 2 and growth > 1 and upper_log(r) < tree.exponent*lower_log(growth)
    assert len(eta) == len(active) == len(profile['lows'])
    assert all(0 < fee < Q(1, 8) for fee in eta)
    assert all(0 < c < Q(1, 3) for c in active)
    assert 0 < tree.first_floor <= tree.tail_floor < 1
    assert tree.investment(3) == tree.investment(4) and tree.floor(2) == tree.floor(3)
    for j in (1, 2, 3):
        assert 0 < tree.investment(j) < 1
        assert tree.base(j)+tree.investment(j)*(1-tree.floor(j-1)) == 1
        assert upper_log(tree.floor(j)) < r*lower_log(tree.base(j))
    idle_entry = [tree.investment(j)*tree.floor(j-1)/tree.base(j) for j in (2,3)]
    offset = reserve*(lower_log(idle_entry[0])+rho/(1-rho)*lower_log(idle_entry[1]))
    good, bad = [lower_log(1+v) for v in eta], [lower_log(1-v) for v in eta]
    e = [h*a+(1-h)*b for h,a,b in zip(profile['lows'], good, bad, strict=True)]
    slopes = [p/2+lower_log(1-c)-FEE for p,c in zip(e,active,strict=True)]
    entry = [lower_log(c/((1-c)*(1+v))) for c,v in zip(active,eta,strict=True)]
    first = lower_log(tree.investment(1)/tree.base(1))
    heavy_cash = r*slopes[0]+offset+first
    light_cash = [r*slopes[min(j+1,len(e)-1)]+offset+w for j,w in enumerate(entry)]
    heavy = heavy_cash - effective*max(u-v for u,v in zip(e,bad,strict=True))
    light = min(B-effective*(p-h*b) for B,p,h,b in zip(
        light_cash,e,profile['highs'],bad,strict=True))
    root = slopes[-1]+reserve*sum((rho**i*lower_log(tree.base(i+1))*
                                   (1 if i<2 else 1/(1-rho)) for i in range(3)), Q(0))
    assert min(*e, heavy, light,root) > 0
    return {'fanout': r, 'strict_rate_upper': str(tree.exponent), 'root_slope': float(root),
            'heavy_margin': float(heavy), 'light_margin': float(light),
            'heavy_cash': float(heavy_cash), 'light_cash': list(map(float,light_cash)),
            'dictionary_cap': float(profile['dictionary_cap']),
            'current_light_high_mass': list(map(float,profile['light_current_high'])),
            'future_high_factor': float(profile['future_high_factor'])}


def crossing(profiles):
    result = {}
    for k, child in ((6,6), (6,5), (5,5)):
        parent, projected = profiles[k], profiles[child]
        V, d, a, rho, reserve = (parent[key] for key in ('density','delta','alpha','rho','reserve'))
        assert 0 < projected['rho'] <= rho < 1
        cap = max(V**child/a, V**child/(d*reserve),
                  V**(child+1)*projected['reserve']/(rho*reserve))
        result[f'{k}->{child}'] = floor(cap)+1
    return result


def paid_witness(returns, point, gain_guards, side, coordinate):
    """Cash lower bound when the output fails through this coordinate."""
    return sum(min(0, g) + (max(0, g) if side*x[coordinate] <= side*point[coordinate] else 0)
               for x,g in zip(returns, gain_guards, strict=True))


def compare_bounds():
    """Check both formulas on exact finite weights and signed paid guards."""
    checks = 0
    cap = Q(9)
    for a,b,c in product(range(5), repeat=3):
        multipliers = (cap/3, cap/2, cap)
        weights = (Q(1,4), Q(1,2), Q(1,4))
        score = sum(q*y for q,y in zip(weights,(a,b,c),strict=True))
        actual = sum(q*y/t for q,y,t in zip(weights,(a,b,c),multipliers,strict=True))
        assert actual >= alternative_cap(score, weights[-1]*c, cap)
        checks += 1
    for u,v,w in product(range(-2,3), repeat=3):
        gains = (u,v,w)
        children = ((-1,), (0,), (1,))
        for h, chosen in product((-1,1), range(-1,2)):
            y = (chosen,)
            base = paid_witness(children,y,gains,h,0)
            for subset in product((0,1),repeat=3):
                if all(h*x[0] > h*y[0] or use for x,use in zip(children,subset,strict=True)):
                    assert base <= sum(g for g,use in zip(gains,subset,strict=True) if use)
                    checks += 1
    # Two well-paid probes suffice despite one negative and only two witnesses of five.
    assert paid_witness(((0,), (0,), (1,), (1,), (1,)), (0,), (4,4,-1,1,1), 1, 0) == 7
    return checks


def priced_readout(profile):
    """A local real cash market can defeat the simple maximum-refund guard."""
    tree, eta, active = parameters(6)
    chart = LayeredMotherChart(((Q(1), Q(1)),), (0,))
    ret = (0, 0)
    labels, _ = soft_labels(chart, ret)
    assert labels == (1, 1)
    menus = ((1, ((0, -2),)), (1, ((0, -4),)), (-1, ((0, 4),)),
             (1, ((1, 0),)), (-1, ((1, 0),)))
    child_rate, child_part = eta[1], active[1]
    cash_rate = (1-child_part)*child_rate
    plus = 1+cash_rate*(1-FEE)
    minus = 1-cash_rate*(1+FEE)
    assert 0 < minus < 1 < plus < 2*minus
    shown = 16
    opening = (Q(1), Q(2**shown), Q(2**shown), Q(1), Q(1))
    wealth = opening
    for _ in range(shown):
        effective = [(h, cash_rate*w, menu)
                     for (h, menu),w in zip(menus,wealth,strict=True)]
        price, value = circulation_price(effective, 2)
        assert price == (-4, 0)
        assert value == sum(w*max(0, *(b-h*price[i] for i,b in menu))
                            for h,w,menu in effective)
        direction = tuple((x > y)-(x < y) if x != y else z
                          for x,y,z in zip(ret,price,labels,strict=True))
        gains = tuple(menu_gain(h,menu,price,direction) for h,menu in menus)
        assert gains == (1,0,-1,0,-1)
        updated = tuple((1+cash_rate*(g-FEE))*w for g,w in zip(gains,wealth,strict=True))
        assert min(updated) > 0 and sum(updated) <= sum(wealth)
        wealth = updated
    assert wealth[0]/opening[0] == plus**shown

    # With lead-anchor wealth 2**r the same positive and negative slopes
    # dominate at each of r rounds. A leaf refunds all investment.
    r = tree.fanout
    assert r > shown and child_rate < Q(1, 8)
    entry = active[0]/((1-active[0])*(1+eta[0]))
    actual_bonus_lower = lower_log(entry)+r*lower_log(plus)
    heavy, light = observed_tail(profile, (), (actual_bonus_lower, *([Q(0)]*(len(eta)-1))))
    score_upper = r*child_rate/2
    assert heavy == 0 and light[0] > Q(3,14)*score_upper
    return {'actual_quotes': shown, 'account_updates': shown*len(menus),
            'extended_quotes': r, 'current_bonus_lower': float(actual_bonus_lower),
            'guard_high_lower': float(light[0]), 'allowance_upper': float(Q(3,14)*score_upper)}


def checks():
    profiles = {k: sampling_profile(k) for k in (6,5)}
    rates = {mode: schedule(mode,REGULAR_RATES) for mode in ('mixed','market_bits')}
    assert Q('42.173011001')-Q(rates['mixed']['total']) > 1
    assert Q('42.224235988')-Q(rates['market_bits']['total']) > 1
    return {'cash': {k: funding_certificate(k, profiles[k]) for k in profiles},
            'crossings': crossing(profiles), 'checks': compare_bounds(), 'conditional': rates,
            'local_priced_readout': priced_readout(profiles[6])}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
