"""Rational certificates for stratified activation and adaptive menu clipping."""

from dataclasses import dataclass
from fractions import Fraction as Q
import json
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage27.rates import schedule
from research.stage28.tree import Tree, TREES, certify, certify_cash, params


@dataclass(frozen=True)
class Sampling:
    tree: Tree
    independent_weight: Q
    light_fraction: Q


TREES_WITH_CLIPPING = {
    5: Sampling(
        params(5, 22155, 1, '.6515', '.00001929', '.00005542',
              '.15218275', '2.01520161', '.05720999', '.78837003', '31.438'),
        Q('.07083'), Q('.9898'),
    ),
    6: Sampling(
        params(6, 67483, 1, '.6815', '.00000567', '.00001782',
              '.12865056', '2.06104549', '.03913556', '.86623029', '29.727'),
        Q('.06825'), Q('.9974'),
    ),
    7: Sampling(
        params(7, 146101, 1, '.6690', '.000002745', '.00000830',
              '.11339787', '2.00670256', '.02610336', '.94196411', '29.627'),
        Q('.01950'), Q('.9941'),
    ),
}


def boosted_count(k, high_mass, weight):
    """Return the mixture's probabilities for the number of boosted draws."""
    mean = k * high_mass
    below = mean // 1
    above_weight = mean - below
    return tuple(
        weight * comb(k, j) * high_mass**j * (1 - high_mass)**(k - j)
        + (1 - weight) * (
            (1 - above_weight) * (j == below)
            + above_weight * (j == below + 1)
        )
        for j in range(k + 1)
    )


def envelope_probabilities(delta, normalizer, density, steps):
    """Masses at the normalized density values lambda^(-j)."""
    edges = (Q(1), *(delta / density**i for i in range(steps)), Q(0))
    masses = [
        (edges[i] - edges[i+1]) * density**i / normalizer**(steps-i)
        for i in range(steps + 1)
    ]
    assert sum(masses) == 1 and min(masses) > 0
    return masses[::-1]


def product_probabilities(single, count):
    """Convolve the laws of the number of unboosted steps."""
    probabilities = [Q(1)]
    for _ in range(count):
        updated = [Q(0)] * (len(probabilities) + len(single) - 1)
        for i, p in enumerate(probabilities):
            for j, q in enumerate(single):
                updated[i+j] += p * q
        probabilities = updated
    assert sum(probabilities) == 1
    return probabilities


def vanished_mass(single, count, clip, boost):
    return sum(
        probability * max(0, 1 - clip * boost**j)
        for j, probability in enumerate(product_probabilities(single, count))
    )


def cross_block_transfers(trees, independent_weights=None, cuts=None):
    """Check future mass decay and bound each projected class at the cuts."""
    if independent_weights is None:
        independent_weights = {k: p.independent_weight for k,p in TREES_WITH_CLIPPING.items()}
    if cuts is None:
        cuts = ((7,7), (7,6), (6,6), (6,5), (5,5), (5,4), (4,4))
    geometry = {}
    for k, p in trees.items():
        delta, rho = p.delta, p.decay
        boost = p.boost_root**2
        density = boost/(1+(boost-1)*delta)
        alpha = independent_weights.get(k, Q(1))
        counts = boosted_count(k, delta*density, alpha)
        activation = max(w/(comb(k,j)*delta**j*(1-delta)**(k-j))
                         for j,w in enumerate(counts))
        reserve = activation*rho/(delta*density**(k+1))
        geometry[k] = delta, rho, density, alpha, reserve

    bounds = {}
    for k, kp in cuts:
        delta, rho, density, alpha, reserve = geometry[k]
        _, child_rho, _, _, child_reserve = geometry[kp]
        assert 0 < child_rho <= rho < 1 and 0 < alpha <= 1
        assert child_reserve > 0 and reserve > 0
        candidates = (density**kp/alpha, density**kp/(delta*reserve),
                      density**(kp+1)*child_reserve/(rho*reserve))
        upper = max(candidates) // 1 + 1
        assert all(c < upper for c in candidates)
        bounds[f'{k}->{kp}'] = upper
    return bounds


def certify_sampling(param):
    p = param.tree
    k = p.slots
    z, delta, rho = p.boost_root, p.delta, p.decay
    independent, fraction = param.independent_weight, param.light_fraction
    boost = z*z
    normalizer = 1 + (boost - 1) * delta
    growth = z / normalizer
    density = boost / normalizer
    transfer = density**(k+1) / rho
    assert 0 < delta < Q(1, 2) and 0 < rho < 1 and density > 1
    assert 0 < independent <= 1 and 0 < fraction <= 1

    high_mass = delta * density
    counts = boosted_count(k, high_mass, independent)
    assert sum(counts) == 1 and sum(j*w for j,w in enumerate(counts)) == k*high_mass
    for t in range(1, k):
        expected = sum(max(j-t, 0)*w for j,w in enumerate(counts))
        original = sum(max(j-t, 0) * comb(k,j) * high_mass**j * (1-high_mass)**(k-j)
                       for j in range(k+1))
        assert expected <= original
    activation = max(w/(comb(k,j)*delta**j*(1-delta)**(k-j)) for j,w in enumerate(counts))
    reserve = activation / (delta * transfer)
    assert reserve > 0

    # The raw clipping factor is C times the guaranteed surviving mass.
    # Once the pointwise lower bound reaches the full product, it stays full.
    increase = fraction * transfer / density**k
    assert increase > 1
    clip = independent * increase
    ordinary_hit = 1 - (1 - delta)**k
    midpoint_hit = 1 - (1 - delta/2)**k
    guaranteed_hit = ordinary_hit
    losses = []
    step = 1
    while clip < 1:
        single = envelope_probabilities(delta, normalizer, density, step)
        loss = vanished_mass(single, k, clip, boost)
        one_position_loss = vanished_mass(single, k-1, clip, boost)
        assert fraction <= 1-loss
        assert 2*midpoint_hit-loss >= ordinary_hit
        full_band = (ordinary_hit-loss)/(1-loss)
        midpoint = 2*midpoint_hit-k*delta*one_position_loss
        assert 0 < full_band <= midpoint
        guaranteed_hit = min(guaranteed_hit, full_band)
        losses.append((loss, one_position_loss))
        clip *= increase
        step += 1
    assert Q(1,2) < guaranteed_hit <= ordinary_hit
    finance = certify_cash(p, growth, reserve, transfer, guaranteed_hit)
    return {**finance, 'reserve': float(reserve),
            'activation_transfer_over_density_power': float(activation/density**k),
            'guaranteed_hit': float(guaranteed_hit),
            'light_phases_checked': len(losses),
            'mass_lost_upper': [float(loss) for loss, _ in losses]}


def checks():
    local = {4: certify(TREES[4])}
    local.update((k, certify_sampling(p)) for k, p in TREES_WITH_CLIPPING.items())
    trees = {4: TREES[4], **{k: p.tree for k,p in TREES_WITH_CLIPPING.items()}}
    rates = {k: p.exponent for k,p in trees.items()}
    return {'local': local, 'cross_block_transfer_upper': cross_block_transfers(trees),
            'mixed': schedule('mixed', (7,6), rates),
            'market_bits': schedule('market_bits', (7,6,5,4), rates)}


if __name__ == '__main__':
    print(json.dumps(checks(), indent=2))
