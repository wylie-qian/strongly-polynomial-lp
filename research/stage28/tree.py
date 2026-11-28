"""Rational certificates for investing dormant capital by time to activation."""

from dataclasses import dataclass
from fractions import Fraction as Q
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage25.charge import FEE, dyadic, log_bounds
from research.stage27.rates import schedule


@dataclass(frozen=True)
class Tree:
    slots: int
    fanout: int
    horizon: int
    tail_floor: Q
    initial_investment: Q
    tail_investment: Q
    delta: Q
    boost_root: Q
    eta: Q
    decay: Q
    exponent: Q

    def investment(self, distance):
        if distance == 0:
            return 2 * self.initial_investment
        if distance == 1:
            return self.initial_investment
        if distance <= self.horizon:
            return Q(1)
        return self.tail_investment

    def floor(self, distance):
        if distance == 0:
            return Q(0)
        if distance < self.horizon:
            return 1 - self.initial_investment * self.fanout**distance
        return self.tail_floor

    def base(self, distance):
        c = self.investment(distance)
        return 1 - c + c * self.floor(distance - 1)


def params(k, r, horizon, f, c1, ct, delta, z, eta, rho, a):
    return Tree(k, r, horizon, dyadic(f, 40), dyadic(c1, 180), dyadic(ct, 48),
                Q(delta), Q(z), dyadic(eta, 32), Q(rho), Q(a))


TREES = {
    4: params(4, 20501, 2, '.1168', '5.100e-9', '.00011835',
              '.18131124', '2.00013103', '.07246663', '.43209076', '38.360'),
    5: params(5, 46079, 2, '.3927', '4.392e-10', '.00003335',
              '.14975213', '2.09572014', '.06067749', '.58195246', '32.626'),
    6: params(6, 125879, 3, '.5714', '2.799e-16', '.00001036',
              '.12784040', '2.12563767', '.04888594', '.71719363', '30.689'),
    7: params(7, 370861, 6, '.6748', '1.510e-34', '.000003258',
              '.11178804', '2.12173662', '.03864186', '.81964521', '30.397'),
}


def lower_log(x):
    return log_bounds(x)[0]


def upper_log(x):
    return log_bounds(x)[1]


def certify(p):
    """Verify the independent-sampling tree."""
    k = p.slots
    normalizer = 1 + (p.boost_root**2 - 1) * p.delta
    growth = p.boost_root / normalizer
    density = p.boost_root * growth
    reserve = p.decay / (p.delta * density)
    transfer = density**(k+1) / p.decay
    assert max(density**k, density**k / (p.delta * reserve)) == transfer
    hit = 1 - (1 - p.delta)**k
    return certify_cash(p, growth, reserve, transfer, hit)


def certify_cash(p, growth, reserve, transfer, hit):
    """Verify the shared financial inequalities once the sampling is proved."""
    k, r, horizon = p.slots, p.fanout, p.horizon
    c1, ca = (p.investment(d) for d in (1, 0))
    assert r > 1 and r % 2 == 1
    assert horizon >= 1 and reserve > 0 and transfer > 0
    assert 0 < ca < Q(1, 3) and 0 < p.eta < Q(1, 8)
    assert 0 < p.tail_investment < 1 and 0 < p.decay < 1
    assert 0 < p.delta < Q(1, 2) and p.boost_root > 1

    # The first floors are certified by Bernoulli's inequality. The final
    # floor is checked both on entry into the constant tail and within it.
    for d in range(1, horizon):
        assert 0 < p.floor(d) < 1
        assert p.floor(d) == 1 - r * (1 - p.base(d))
    assert 0 < p.tail_floor < 1
    if horizon > 1:
        assert p.tail_floor < p.floor(horizon - 1)
    for d in (horizon, horizon + 1):
        assert upper_log(p.floor(d)) < r * lower_log(p.base(d))

    assert growth > 1 and upper_log(r) < p.exponent * lower_log(growth)

    bad = lower_log(1 - p.eta)
    epsilon = hit * lower_log(1 + p.eta) + (1 - hit) * bad
    assert epsilon > 0

    # All dormant entry factors at distances < horizon are exactly one.
    # The other entry factors are the same and carry a geometric total mass.
    cap = p.investment(horizon + 1)
    tail_entry = cap * p.floor(horizon) / p.base(horizon + 1)
    assert 0 < tail_entry < 1
    tail_mass = reserve * p.decay**(horizon - 1) / (1 - p.decay)
    active_in = ca / ((1 - ca) * (1 + p.eta))
    activated_in = c1 / (1 - c1)
    assert 0 < activated_in <= active_in < 1

    market_rate = epsilon / 2 + lower_log(1 - ca) - FEE
    ordinary = market_rate + (
        lower_log(activated_in) + tail_mass * lower_log(tail_entry)
    ) / r
    ordinary_need = transfer * (epsilon - bad) / r
    root = market_rate
    for d in range(1, horizon + 1):
        root += reserve * p.decay**(d - 1) * lower_log(p.base(d))
    root += tail_mass * p.decay * lower_log(p.base(horizon + 1))
    sigma = Q(1 + (ordinary_need * 10**12) // 1, 10**12)
    assert ordinary_need < sigma < min(ordinary, root)

    # All possible cash coefficients at a cut are positive fixed rationals.
    # Sending the balance after retention yields the same locked benchmark
    # as an ordinary edge. There is no need to evaluate any large power.
    cross = [active_in]
    for d in range(1, horizon + 2):
        investment = p.investment(d)
        floor = p.floor(d - 1)
        locked = p.base(d)
        sent = investment * (1 - floor)
        assert locked + sent == 1 and 0 < sent < 1
        cross.append(sent / locked)

    return {
        'slots': k, 'fanout': r, 'horizon': horizon,
        'tree_rate_upper': str(p.exponent), 'score_rate': str(sigma),
        'failure_coefficient': float(transfer),
        'ordinary_margin_per_quote': float(ordinary - sigma),
        'root_margin_per_quote': float(root - sigma),
        'minimum_cross_cash_coefficient': float(min(cross)),
    }


def checks():
    local = {k: certify(p) for k, p in TREES.items()}
    assert all(TREES[k].decay < TREES[k+1].decay for k in (4, 5, 6))
    rates = {k: p.exponent for k, p in TREES.items()}
    mixed = schedule('mixed', (7, 6), rates)
    bits = schedule('market_bits', (7, 6, 5, 4), rates)
    return {'local': local, 'mixed': mixed, 'market_bits': bits}


if __name__ == '__main__':
    print(json.dumps(checks(), indent=2))
