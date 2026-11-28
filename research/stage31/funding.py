"""Rational six-slot certificate with clipped activation counts."""

from dataclasses import asdict
from fractions import Fraction as Q
from itertools import product
import json
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage28.clip import envelope_probabilities, vanished_mass
from research.stage28.tree import FEE, dyadic, lower_log, upper_log
from research.stage29.pay import PARAMETERS, parameters, phase_bounds, real_tree
from research.stage30.rates import ReturnTree


SIX_RATE = Q('29.224')
SIX = parameters(
    6, 51607, '3.5e-13', '.90645539', '.000000406', '.000555175',
    '.00002034420', '.12868521', '2.03770482', '.03330431', '.93096148',
    SIX_RATE, '.01397585', '.97094000')
THETA = Q('.13713783')


def tree_parameters():
    prior, alpha, gamma = SIX
    tree = ReturnTree(**asdict(prior), second_investment=dyadic('.00000190308', 48))
    return tree, alpha, gamma


def binomial(slots, p):
    return tuple(comb(slots, j) * p**j * (1-p)**(slots-j) for j in range(slots+1))


def activation_counts(k, delta, high, alpha, density, theta):
    independent = binomial(k, high)
    unboosted = binomial(k, delta)
    center = int(k*high)
    assert 0 < center < k-1 and 0 < alpha <= theta < 1
    limit = alpha * density**k
    counts = [theta * independent[j] if j < center else
              min(independent[j], limit * unboosted[j]) if j > center+1 else Q(0)
              for j in range(k+1)]
    mass = 1-sum(counts)
    moment = k*high-sum(j*c for j,c in enumerate(counts))
    counts[center] = (center+1)*mass-moment
    counts[center+1] = moment-center*mass
    assert sum(counts) == 1 and sum(j*c for j,c in enumerate(counts)) == k*high
    for j, (weight, base, pre) in enumerate(zip(counts, independent, unboosted, strict=True)):
        assert alpha * base <= weight <= limit * pre
        if j not in (center, center+1):
            assert weight <= base
    assert counts[-1] == limit * unboosted[-1] == alpha * independent[-1]
    return counts, independent, limit


def endpoint_probs(masses, split, count):
    """Law of the two band occupancies with a prescribed split of the draws."""
    distribution = {(0, 0): Q(1)}
    for step in range(count):
        updated = {}
        for (old_j, new_j), weight in distribution.items():
            for (a, b), part in masses[int(step >= split)].items():
                key = old_j+a, new_j+b
                updated[key] = updated.get(key, Q(0)) + weight*part
        distribution = updated
    assert sum(distribution.values()) == 1
    return distribution


def first_light_loss(k, delta, high, norm, density, cap, counts, independent):
    """Enclose all possible overlaps of the two bands by endpoint mixtures."""
    assert delta <= high and delta+high < 1
    losses = {(j, i): max(Q(0), 1-cap*counts[j]/independent[j]/(density**i/norm**(k-i)))
              for j,i in product(range(k+1), repeat=2)}

    def four_cells(overlap):
        return {(1, 1): density*overlap, (0, 1): density*(delta-overlap),
                (1, 0): (high-overlap)/norm, (0, 0): (1-high-delta+overlap)/norm}

    divisions = 8
    ends = tuple(four_cells(delta*Q(i, divisions)) for i in range(divisions+1))
    total, conditional = Q(0), Q(0)
    for pair in zip(ends, ends[1:]):
        for s in range(k+1):
            probabilities = endpoint_probs(pair, s, k)
            total = max(total, sum(w*losses[j, i] for (j, i), w in probabilities.items()))
        for s in range(k):
            probabilities = endpoint_probs(pair, s, k-1)
            conditional = max(conditional, max(
                sum(w*losses[j+a, i+b] for (j,i),w in probabilities.items())
                for a,b in product(range(2), repeat=2)))
    return total, conditional


def phase_certificate(tree, alpha, gamma, theta):
    k, d, z, rho = tree.slots, tree.delta, tree.boost_root, tree.decay
    boost = z*z
    normalizer = 1+(boost-1)*d
    density = boost/normalizer
    high = d*density
    transfer = density**(k+1)/rho
    cap = gamma*transfer
    counts, independent, act = activation_counts(k, d, high, alpha, density, theta)
    reserve = act/(d*transfer)
    assert cap > density**k and 0 < alpha < gamma < 1 and 0 < d < min(high, 1-high)
    hit = 1-(1-d)**k
    middle = 1-(1-d/2)**k
    # Any missed-product factor is at least its smaller value on the rectangle
    # given by a short interval of possible overlap with the old band.
    pieces = 64
    miss = min(sum(weight * (1-d*Q(i+1, pieces)/high)**j
                   * (1-d*(1-Q(i, pieces))/(1-high))**(k-j)
                   for j, weight in enumerate(counts)) for i in range(pieces))
    first_loss, first_conditional = first_light_loss(
        k, d, high, normalizer, density, cap, counts, independent)
    hit_lower, hit_upper = [hit], [1-miss]
    raw_masses = []
    increase = cap/density**k
    beta, age = alpha*increase, 1
    while beta < 1:
        if age == 1:
            loss, conditional = first_loss, first_conditional
        else:
            law = envelope_probabilities(d, normalizer, density, age)
            loss = vanished_mass(law, k, beta, boost)
            conditional = vanished_mass(law, k-1, beta, boost)
        lower = (hit-loss)/(1-loss)
        assert gamma <= 1-loss and 2*middle-loss >= hit
        assert Q(1, 2) < lower <= 2*middle-k*d*conditional
        hit_lower.append(lower)
        hit_upper.append(min(Q(1), hit/(1-loss)))
        raw_masses.append(loss)
        beta *= increase
        age += 1
        assert age < 10
    return transfer, reserve, hit_lower+[hit], hit_upper+[hit], raw_masses


def cash_certificate(tree, alpha, gamma, theta):
    r, eta, rho = tree.fanout, tree.eta, tree.decay
    growth = tree.boost_root/(1+(tree.boost_root**2-1)*tree.delta)
    assert r > 1 and r % 2 and growth > 1 and upper_log(r) < tree.exponent*lower_log(growth)
    assert 0 < eta < Q(1, 8) and 0 < rho < 1
    transfer, reserve, lows, highs, lost = phase_certificate(tree, alpha, gamma, theta)
    assert 0 < reserve and 0 < tree.first_floor <= tree.tail_floor < 1
    for d in (1, 2, 3):
        assert 0 < tree.investment(d) < 1
        assert upper_log(tree.floor(d)) < r*lower_log(tree.base(d))
        assert tree.base(d) + tree.investment(d)*(1-tree.floor(d-1)) == 1
    assert tree.floor(2) == tree.floor(3) and tree.investment(3) == tree.investment(4)
    c0, c1, c2, c3 = (tree.investment(d) for d in range(4))
    assert 0 < c0 < Q(1, 3)
    k0, ka = c1/(1-c1), c0/((1-c0)*(1+eta))
    entry = reserve*(lower_log(c2*tree.floor(1)/tree.base(2))
                     + rho/(1-rho)*lower_log(c3*tree.floor(2)/tree.base(3)))
    bad, good = lower_log(1-eta), lower_log(1+eta)
    charge = [h*good+(1-h)*bad for h in lows]
    assert min(charge) > 0
    base = lower_log(1-c0)-FEE
    scores = [r*(e/2+base)+entry+lower_log(k0 if j == 0 else ka)
              for j,e in enumerate(charge)]
    heavy = scores[0]-transfer*(max(charge)-bad)
    light = min(scores[min(j+1,len(scores)-1)]-transfer*(e-h*bad)
                for j,(e,h) in enumerate(zip(charge, highs, strict=True)))
    slope = charge[-1]/2+base+reserve*(
        lower_log(tree.base(1))+rho*lower_log(tree.base(2))
        +rho**2/(1-rho)*lower_log(tree.base(3)))
    assert min(heavy, light, slope) > 0, (float(heavy), float(light), float(slope))
    return {'fanout': r, 'tree_rate_upper': str(tree.exponent), 'growth': str(growth),
            'heavy_margin': float(heavy), 'light_margin': float(light), 'root_slope': float(slope),
            'raw_light_loss_upper': [float(v) for v in lost],
            'hit_lower': [float(v) for v in lows], 'hit_upper': [float(v) for v in highs]}


def crossing_certificate(tree, alpha, gamma):
    five, a5, g5 = PARAMETERS[5]
    _, v5, *_ = phase_bounds(five.slots, five.delta, five.boost_root, five.decay, a5, g5)
    _, v6, *_ = phase_certificate(tree, alpha, gamma, THETA)
    data = {6: (tree, alpha, v6), 5: (five, a5, v5)}
    cuts = {}
    for k, p in ((6, 6), (6, 5), (5, 5)):
        current, a, v = data[k]
        child, _, vp = data[p]
        assert child.decay <= current.decay
        z, delta, rho = current.boost_root, current.delta, current.decay
        density = z*z/(1+(z*z-1)*delta)
        estimates = density**p/a, density**p/(delta*v), density**(p+1)*vp/(rho*v)
        cuts[f'{k}->{p}'] = int(max(estimates))+1
    return cuts


def checks():
    tree, alpha, gamma = tree_parameters()
    exact = cash_certificate(tree, alpha, gamma, THETA)
    return {'certificate': exact, 'cuts': crossing_certificate(tree, alpha, gamma),
            'cold_markets': [real_tree(sign, tree) for sign in (1, -1)]}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
