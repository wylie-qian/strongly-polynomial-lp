"""Exact lower bounds for the stationary full-band transfer certificate."""

from dataclasses import replace
from fractions import Fraction as Q
from itertools import product
import json
from math import ceil, floor, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import menu_gain
from research.stage27.rates import FLOW_SLACK, decimal9
from research.stage28.tree import FEE, dyadic, lower_log, upper_log
from research.stage31.funding import phase_certificate
from research.stage31.rates import funded_tree, strict_quota

SIX_RATE = Q('29.17301')
FIVE_RATE = Q('30.74808')


def phase_parameters(slots):
    tree, *_ = funded_tree(slots)
    if slots == 6:
        fanout, rate = 39359, SIX_RATE
        geometry = ('.12885134394927', '1.97247473102750', '.93067653112745',
                    '.01093790697719', '.9786820', '.02199820620576')
        rates = ('.035477737309', '.036087403888', '.034171901747',
                 '.030128142563', '.026726322017', '.023776659914')
        active = ('5.62785767882e-8', '2.06082850159e-10', '8.46717248495e-8',
                  '8.47840739836e-8', '8.52081231402e-8', '8.50114069799e-8')
        balances = ('.000883509400321', '.00000363120608402', '.0000272682712315',
                    '7.779e-16', '.8664')
    elif slots == 5:
        fanout, rate = 16069, FIVE_RATE
        geometry = ('.15294828094018', '1.99344512130372', '.82838398892898',
                    '.03612714538511', '.9738020', '.21130950327894')
        rates = ('.058478324273', '.059717530454', '.058606129902', '.057648814708')
        active = ('5.50800698533e-5', '1.16911812496e-8', '1.23564839260e-9', '3.76719737192e-5')
        balances = ('.000460702064709', '.0000242508423278', '.0000751409295137',
                    '.00060828', '.67715')
    else:
        raise ValueError(slots)
    c1, c2, c3, f1, ftail = balances
    delta, z, rho, alpha, gamma, theta = map(Q, geometry)
    payment_rates = tuple(dyadic(value, 32) for value in rates)
    investments = tuple(dyadic(value, 180) for value in active)
    tree = replace(tree, fanout=fanout, exponent=rate, eta=payment_rates[-1],
                   delta=delta, boost_root=z, decay=rho,
                   active_investment=investments[-1], initial_investment=dyadic(c1, 180),
                   second_investment=dyadic(c2, 48), tail_investment=dyadic(c3, 48),
                   first_floor=dyadic(f1, 180), tail_floor=dyadic(ftail, 40))
    return tree, alpha, gamma, theta, payment_rates, investments


def phase_cash(slots):
    tree, alpha, gamma, theta, payment_rates, investments = phase_parameters(slots)
    cap, reserve, lows, highs, _ = phase_certificate(tree, alpha, gamma, theta)
    r, rho, z, d = tree.fanout, tree.decay, tree.boost_root, tree.delta
    growth = z / (1+(z*z-1)*d)
    assert 1 < growth and r % 2 and upper_log(r) < tree.exponent*lower_log(growth)
    minorant, intermediate = ((Q(3889, 2706), Q(15345, 526)) if slots == 6 else
                              (Q(5548, 4049), Q(20017, 651)))
    assert 1 < minorant < growth and intermediate < tree.exponent
    assert (r**intermediate.denominator * minorant.denominator**intermediate.numerator
            < minorant.numerator**intermediate.numerator)
    assert len(payment_rates) == len(investments) == len(lows) == len(highs)
    assert all(0 < eta < Q(1, 8) for eta in payment_rates)
    assert all(0 < c < Q(1, 3) for c in investments)
    assert 0 < tree.first_floor <= tree.tail_floor < 1
    assert tree.investment(3) == tree.investment(4) and tree.floor(2) == tree.floor(3)
    floors = []
    for distance in (1, 2, 3):
        c, b = tree.investment(distance), tree.base(distance)
        assert 0 < c < 1 and 0 < b < 1
        assert b+c*(1-tree.floor(distance-1)) == 1
        floors.append(r*lower_log(b)-upper_log(tree.floor(distance)))
    first_entry = tree.investment(1)/tree.base(1)
    future_entries = [tree.investment(j)*tree.floor(j-1)/tree.base(j) for j in (2, 3)]
    tail = reserve*(lower_log(future_entries[0]) + rho/(1-rho)*lower_log(future_entries[1]))
    bad = [lower_log(1-eta) for eta in payment_rates]
    charge = [h*lower_log(1+eta)+(1-h)*b
              for h, eta, b in zip(lows, payment_rates, bad, strict=True)]
    local = [e/2+lower_log(1-c)-FEE for e, c in zip(charge, investments, strict=True)]
    active_entries = [c/((1-c)*(1+eta))
                      for c, eta in zip(investments, payment_rates, strict=True)]
    heavy = r*local[0]+tail+lower_log(first_entry)-cap*max(
        e-b for e, b in zip(charge, bad, strict=True))
    light = min(r*local[min(s+1,len(local)-1)]+tail+lower_log(entry)-cap*(e-u*b)
                for s, (entry, e, u, b) in enumerate(zip(active_entries, charge, highs, bad, strict=True)))
    slope = local[-1]+reserve*(
        lower_log(tree.base(1))+rho*lower_log(tree.base(2))
        +rho**2/(1-rho)*lower_log(tree.base(3)))
    assert min(*charge, *floors, heavy, light, slope) > 0
    return {'fanout': r, 'strict_rate_upper': str(tree.exponent),
            'heavy_margin': float(heavy), 'light_margin': float(light),
            'floor_margin': float(min(floors)), 'root_slope': float(slope),
            'growth_minorant': str(minorant), 'intermediate_rate': str(intermediate)}


def phase_market():
    """Verify actual clearance and cash with different per-account rates."""
    menus = ((1, ((0, 2), (1, 0))), (-1, ((1, 3), (2, 0))),
             (-1, ((0, 0), (1, 3))), (1, ((1, 3), (2, 4))))
    _, _, _, _, payment_rates, investments = phase_parameters(6)
    wealth = (Q(5), Q(2), Q(4), Q(7))
    contributions = tuple((1-c)*w*eta for c, w, eta in zip(
        investments[:4], wealth, payment_rates[:4], strict=True))
    effective = [(h, w, options) for (h, options), w in zip(menus, contributions, strict=True)]
    price, dual = circulation_price(effective, 3)
    assert dual == sum(w*max(0, *(b-h*price[i] for i, b in options))
                       for h, w, options in effective)
    for direction in product((-1, 1), repeat=3):
        gains = [menu_gain(h, options, price, direction) for h, options in menus]
        new_wealth = [w+a*g for w, a, g in zip(wealth, contributions, gains, strict=True)]
        assert min(new_wealth) > 0 and sum(new_wealth) <= sum(wealth)
    return {'cleared_price': price, 'feedback_directions': 8, 'account_updates': 32}


def phase_schedules():
    mixed = strict_quota(SIX_RATE)
    bit_head = strict_quota(SIX_RATE*(1-1/FIVE_RATE))
    assert mixed/SIX_RATE > 1 and bit_head/SIX_RATE+1/FIVE_RATE > 1
    for quota in (mixed, bit_head, Q(1)):
        blocks = ceil(64*quota/FLOW_SLACK)
        assert 64*quota/blocks <= FLOW_SLACK
    calibration, peak = 7+FLOW_SLACK, Q(81, 4)
    mixed_total = 6+mixed+calibration
    bit_total = 6+bit_head+1+calibration
    assert min(mixed_total, bit_total) > Q(89, 4) and calibration < peak
    return {'mixed': decimal9(mixed_total), 'market_bits': decimal9(bit_total),
            'peak_per_quote': decimal9(peak), 'mixed_quota': decimal9(mixed),
            'market_bits_head_quota': decimal9(bit_head)}


def phase_crossings():
    geometry = {}
    for k in (5, 6):
        tree, alpha, gamma, theta, _, _ = phase_parameters(k)
        _, reserve, *_ = phase_certificate(tree, alpha, gamma, theta)
        delta, z = tree.delta, tree.boost_root
        density = z*z/(1+(z*z-1)*delta)
        geometry[k] = delta, density, alpha, reserve, tree.decay
    bounds = {}
    for k, child in ((6, 6), (6, 5), (5, 5)):
        delta, density, alpha, reserve, rho = geometry[k]
        _, _, _, child_reserve, child_rho = geometry[child]
        assert 0 < child_rho <= rho < 1
        cap = max(density**child/alpha, density**child/(delta*reserve),
                  density**(child+1)*child_reserve/(rho*reserve))
        bounds[f'{k}->{child}'] = floor(cap)+1
    return bounds


def hit(slots, mass):
    return 1 - (1-mass)**slots


def remaining_margin(fanout, hit_upper, transfer_lower):
    """Upper-bound the optimistic heavy margin before the activation debit."""
    active = Q(fanout, 2) - transfer_lower
    linear = active * (2*hit_upper-1) - transfer_lower
    if active <= 0 or linear <= 0:
        return Q(0)
    quadratic = active * (Q(1, 2)-hit_upper/24) + transfer_lower/2
    assert quadratic > 0
    return linear**2 / (4*quadratic)


def activation_debit(reserve_times_cap):
    """Lower-bound ln(2 A)+1-1/(2 A) for A=v_0 C or a lower bound."""
    twice = 2*reserve_times_cap
    return lower_log(twice) + 1-1/twice


def fixed_geometry():
    reports = {}
    for slots, rate, maximum_fanout in ((5, Q(235, 8), 10445), (6, Q(229, 8), 34134)):
        tree, *_ = funded_tree(slots)
        delta, z = tree.delta, tree.boost_root
        normalizer = 1+(z*z-1)*delta
        density, growth = z*z/normalizer, z/normalizer
        assert maximum_fanout**rate.denominator <= growth**rate.numerator
        assert growth**rate.numerator < (maximum_fanout+1)**rate.denominator
        h = hit(slots, delta)
        activation_mass = h / (delta*hit(slots, delta/density))
        cap = density**(slots+1)
        margin = remaining_margin(maximum_fanout, h, cap)
        debit = activation_debit(activation_mass)
        assert margin < debit
        reports[slots] = {'strict_rate_lower': str(rate), 'excluded_fanout': maximum_fanout,
                          'heavy_margin_upper': float(margin), 'activation_debit_lower': float(debit)}
    return reports


def rectangle_rejects(slots, rectangle, rate):
    dl, dh, zl, zh = rectangle
    h = hit(slots, dh)
    if h <= Q(1, 2):
        return True

    # For each z, F decreases in delta. For delta=dl, F^2 has its
    # maximum over the admissible z^2 interval at the clamped stationary point.
    best_z_squared = min(zh**2, max(zl**2, (1-dl)/dl))
    growth_squared = best_z_squared / (1+(best_z_squared-1)*dl)**2
    if growth_squared <= 1:
        return True
    rate_in_squared_growth = rate / 2
    power = growth_squared**rate_in_squared_growth.numerator
    maximum_fanout = int(power)
    denominator = rate_in_squared_growth.denominator
    while denominator > 1:
        assert denominator % 2 == 0
        denominator //= 2
        maximum_fanout = isqrt(maximum_fanout)

    density = zl**2 / (1+(zl**2-1)*dh)
    margin = remaining_margin(maximum_fanout, h, density**(slots+1))
    if margin < 2:
        return True  # A >= 2 and ln(4)+3/4 > 2.
    activation_mass = max(1/dh, max(Q(1, 2), hit(slots, dl))
                          / (dh*hit(slots, dh/density)))
    return margin < activation_debit(activation_mass)


def all_geometries(rate):
    assert lower_log(4)+Q(3, 4) > 2
    counts = {}
    for slots in range(2, 14):
        # H(delta) <= slots*delta implies delta > 1/(2*slots).
        # F > 1 implies 1 < z < (1-delta)/delta < 2*slots-1.
        stack = [(Q(1, 2*slots), Q(1, 2), Q(1), Q(2*slots-1))]
        checked = 0
        while stack:
            rectangle = stack.pop()
            checked += 1
            assert checked <= 100_000, (slots, rectangle)
            if rectangle_rejects(slots, rectangle, rate):
                continue
            dl, dh, zl, zh = rectangle
            if zh-zl > 8*(dh-dl):
                midpoint = (zl+zh)/2
                stack.extend(((dl, dh, zl, midpoint), (dl, dh, midpoint, zh)))
            else:
                midpoint = (dl+dh)/2
                stack.extend(((dl, midpoint, zl, zh), (midpoint, dh, zl, zh)))
        counts[slots] = checked
    # For larger k use r > 2 C >= 2 V^(k+1) > F^(2(k+1)).
    assert 2*(14+1) > rate
    return counts


def checks():
    target = Q(457, 16)
    return {'fixed_stage31_geometry': fixed_geometry(),
            'uniform_strict_rate_lower': str(target), 'rectangles_by_slots': all_geometries(target),
            'phase_cash': {k: phase_cash(k) for k in (5, 6)},
            'phase_market': phase_market(), 'phase_schedules': phase_schedules(),
            'phase_crossings': phase_crossings()}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
