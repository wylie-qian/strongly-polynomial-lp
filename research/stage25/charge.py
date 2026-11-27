"""Rational checks for dormant balances and the scope of the product-sampling proof."""

from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path
import sys


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'stage21'))
from check_block_cost import log_bounds


FEE = Q(1, 2**60)
DECIMAL_GRID = 10**12


def dyadic(value, bits):
    return Q(round(Q(value) * 2**bits), 2**bits)


@dataclass(frozen=True)
class Tree:
    slots: int
    delta: Q
    boost_root: Q
    eta: Q
    c: Q
    decay: Q
    fanout: int
    boundary_fanout: int
    dormant_floors: tuple
    exponent: Q


def tree(k, delta, z, eta, c, rho, r, boundary, floors, a):
    return Tree(k, Q(delta), Q(z), dyadic(eta, 24), dyadic(c, 48), Q(rho), r,
                boundary, tuple(Q(i, 1000) for i in floors), Q(a))


TREES = {
    4: tree(4, '.18076465', '2.00399571', '.06805170', '.000045400563', '.38443997',
            21907, 23115, (349, 504, 593, 652, 693, 724, 748), '38.441'),
    5: tree(5, '.14954067', '2.10808665', '.06014466', '.000019628842', '.56156661',
            50387, 53165, (351, 507, 596, 655, 697, 728, 752), '32.777'),
    6: tree(6, '.12767958', '2.14366315', '.04937934', '.0000069323505', '.70218546',
            141177, 148943, (355, 512, 603, 663, 705, 737, 761), '30.821'),
    7: tree(7, '.11162050', '2.14130360', '.03892925', '.00000228567944', '.79964148',
            425235, 448625, (357, 516, 608, 668, 711, 743, 768), '30.509'),
}
MIXED = ((7, 32768, Q('29.42671')), (6, 1024, Q(1)), (5, 128, Q('.1')))
BITS = ((7, 4096, Q('27.79525')), (6, 128, Q(1)), (5, 128, Q(1)), (4, 128, Q(1)))


def certify(p):
    k, r, b = p.slots, p.fanout, p.boundary_fanout
    assert 0 < p.delta < Q(1, 2) and 1 < p.boost_root
    assert 0 < p.eta < Q(1, 8) and 0 < p.c < Q(1, 3)
    assert 0 < p.decay < 1 and r % 2 == b % 2 == 1 and 1 <= r <= b
    normalizer = 1 + (p.boost_root**2 - 1)*p.delta
    growth = p.boost_root / normalizer
    density = p.boost_root**2 / normalizer
    reserve = p.decay / (p.delta*density)
    mass = 1 + reserve / (1-p.decay)
    transfer = density**(k+1) / p.decay
    assert max(density**k, density**k/(p.delta*reserve), density**(k+1)/p.decay) == transfer

    # At a regular node, holding other payments to their common lower bounds
    # gives a floor for each distance before activation.  The final floor also
    # applies at any larger distance by monotonicity.
    idle_stake = (1-p.c)*(1-p.eta*FEE)
    previous = Q(0)
    for floor in p.dormant_floors:
        assert previous < floor < 1
        assert log_bounds(floor)[1] < b*log_bounds(idle_stake+p.c*previous)[0]
        previous = floor

    idle_factor = p.c / (1-p.c)
    active_factor = idle_factor / (1+p.eta)
    rebates = tuple(idle_factor*f / (1+idle_factor*f) for f in p.dormant_floors)
    assert all(0 < h < p.c for h in rebates)
    maximum_rebate = reserve * (
        sum(p.decay**j*h for j,h in enumerate(rebates[:-1]))
        + p.decay**(len(rebates)-1)*rebates[-1]/(1-p.decay)
    )
    hit = 1 - (1-p.delta)**k
    good = log_bounds(1+p.eta)[0]
    bad = log_bounds(1-p.eta)[0]
    heavy = hit*good+(1-hit)*bad
    epsilon = Q((heavy-mass*FEE)*DECIMAL_GRID // 1 - 1, DECIMAL_GRID)
    child_requirement = transfer*(epsilon-bad+mass*FEE)/r
    sigma = Q(-(-child_requirement*DECIMAL_GRID // 1) + 1, DECIMAL_GRID)
    assert 0 < epsilon < heavy-mass*FEE and child_requirement < sigma

    base = epsilon/2 + mass*(log_bounds(1-p.c)[0]-FEE)
    exit_offset = (log_bounds(active_factor)[0]
                   + (mass-1)*log_bounds(idle_factor)[0] - maximum_rebate)
    regular_margin = base + p.decay*maximum_rebate + exit_offset/r - sigma
    boundary_margin = base + exit_offset/b - sigma
    assert regular_margin > 0 and boundary_margin > 0
    assert growth > 1 and log_bounds(r)[1] < p.exponent*log_bounds(growth)[0]
    assert p.c*Q(1, 2**96) <= (1-p.c)*p.eta*FEE/2
    assert 2*p.c < 1-p.c
    return epsilon, sigma, mass, regular_margin, boundary_margin


def checked_schedule(groups, *, market_bits):
    credit = Q(0)
    prefix = Q(4)
    total, highest = Q(89, 4), Q(81, 4)
    for slots, blocks, quota in groups:
        p = TREES[slots]
        credit += quota/p.exponent
        prefix += quota
        scan = slots + 5 + 80*quota/blocks
        foreground = max(scan, slots+(7 if market_bits else 3))
        total = max(total, 2+prefix+foreground)
        highest = max(highest, foreground)
    total = max(total, 2+prefix+11)
    assert credit > 1
    return prefix, total, highest


def relaxed_floor(slots, exponent):
    """Certify the lower bound on ln(r)/ln(F) using only r >= 2 V^(k+1)(1+1/x)."""
    p = slots + 1
    scale = 2*exponent.denominator
    a = int(exponent*scale)
    numerator_power = (a-2*p*scale)//2
    denominator_power = a-p*scale
    assert numerator_power > 0 and denominator_power > numerator_power

    def maximum_ratio(delta):
        z_squared = max(Q(1), numerator_power*(1-delta)
                        / ((denominator_power-numerator_power)*delta))
        return z_squared**numerator_power/(1-delta+delta*z_squared)**denominator_power

    lower = Q(1, 100)
    assert 2*(1-lower)**slots > 1
    stack = [(lower, Q(1, 2), 0)]
    checked = 0
    while stack:
        lo, hi, level = stack.pop()
        x = 1-2*(1-hi)**slots
        if x <= 0 or maximum_ratio(lo) <= (2*(1+1/x))**scale:
            checked += 1
        else:
            assert level < 24
            middle = (lo + hi)/2
            stack.extend(((lo, middle, level+1), (middle, hi, level+1)))
    return checked


def check_sharp_interfaces():
    """Finite sharpness examples for the observation and transfer interfaces."""
    # Both hypotheses agree on the observed labels.  Outputs satisfying
    # either hypothesis must have opposite signs on the first coordinate.
    proposals = ((2, 1, 5), (-2, -5, -1), (0, -5, 5))
    observed = (1, 1, -1)
    for side, support, expected in ((1, (0, 1), (True, False, False)),
                                    (-1, (0, 2), (False, True, False))):
        successes = []
        for price in proposals:
            surplus = {i: 1-side*price[i] for i in support}
            peak = max(surplus.values())
            assert all(observed[i] == side for i in surplus if surplus[i] == peak)
            successes.append(peak <= 0)
        assert tuple(successes) == expected
    positive_lower, negative_upper = Q(1), Q(-1)
    assert positive_lower > negative_upper

    for p in TREES.values():
        k = p.slots
        normalizer = 1+(p.boost_root**2-1)*p.delta
        density = p.boost_root**2/normalizer
        mass = Q(1, p.delta.denominator)
        boosted_mass = density*mass
        reserve = p.decay/(p.delta*density)
        pivot_probability = mass/p.delta
        old_slots = mass**k
        new_slots = boosted_mass**k
        assert (new_slots*pivot_probability)/(old_slots*reserve*mass) == density**k/(p.delta*reserve)
        assert (new_slots*boosted_mass)/(old_slots*mass*p.decay) == density**(k+1)/p.decay


def main():
    for k,p in TREES.items():
        eps, sigma, mass, regular, boundary = certify(p)
        print(f'k={k}: r={p.fanout}, boundary={p.boundary_fanout}, a<{float(p.exponent):.3f}, '
              f'eps={float(eps):.10g}, sigma={float(sigma):.10g}, M<{int(mass)+1}, '
              f'regular margin={float(regular):.3g}, boundary margin={float(boundary):.3g}')
    assert all(TREES[k-1].decay <= TREES[k].decay for k in (5, 6, 7))

    for name, schedule, market_bits, expected in (('mixed', MIXED, False, '47.52671'),
                                                  ('market bits', BITS, True, '47.79525')):
        query, total, peak = checked_schedule(schedule, market_bits=market_bits)
        assert total == Q(expected) and peak == Q(81, 4)
        print(name, 'quotes', float(query), 'total', float(total), 'peak', float(peak))

    for k, exponent in ((4, '29.2'), (5, '27.8'), (6, '27.9'), (7, '28.7')):
        cells = relaxed_floor(k, Q(exponent))
        print(f'k={k}: relaxed condition forces a>{exponent} ({cells} exact intervals)')
    check_sharp_interfaces()
    print('consistent-label and pointwise-transfer sharpness examples passed')


if __name__ == '__main__':
    main()
