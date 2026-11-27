"""Exact six- and seven-slot certificates with returned dormant capital."""

from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'stage21'))
from check_block_cost import Parameters, log_bounds


PARAMETERS = {
    6: Parameters(F('0.12766585'), F('2.14370348'), F(3229, 2**16), 141643,
                  F(136434673, 2**44), F('1.74073074'), F('0.69996303'), F('4393.457'),
                  F('0.004637542537'), F('0.00171108419502'), 3978, F('30.82628')),
    7: Parameters(F('0.11161146'), F('2.14160587'), F(2551, 2**16), 426951,
                  F(11315711, 2**42), F('2.18279272'), F('0.79796132'), F('16599.792'),
                  F('0.004169326211'), F('0.00170575972087'), 6922, F('30.51349')),
}


def certify(k, p):
    assert 0 < p.delta < F(1, 2) and p.root_boost > 1
    assert 0 < p.c < 1 and 0 < p.eta < F(1, 8)
    assert all(x.denominator & (x.denominator - 1) == 0 for x in (p.c, p.eta))
    assert 0 < p.reserve and 0 < p.rho < 1 and 0 < p.epsilon and 0 < p.sigma
    assert p.r % 2 == 1 and p.root % 2 == 0
    norm = 1 + (p.root_boost**2 - 1) * p.delta
    leaf, density = p.root_boost / norm, p.root_boost**2 / norm
    assert max(density**k, density**k / (p.delta * p.reserve), density**(k+1) / p.rho) < p.transfer
    idle = p.c / (1 - p.c)
    active = idle / (1 + p.eta)
    h = p.c / (3 - 2 * p.c)
    fee = F(1, 2**60)
    assert 2 * idle < 1 and p.r * (idle + fee) < log_bounds(3)[0]
    assert 0 < h < log_bounds(1 + idle / 3)[0]
    assert h < -log_bounds(1 - p.c)[1]
    hit = 1 - (1 - p.delta)**k
    mass = 1 + p.reserve / (1 - p.rho)
    plus, minus = log_bounds(1 + p.eta)[0], log_bounds(1 - p.eta)[0]
    assert p.epsilon + mass * fee < hit * plus + (1 - hit) * minus
    assert p.epsilon + mass * fee < p.sigma * p.r / p.transfer + minus
    charge = (p.epsilon / 2 + mass * log_bounds(1 - p.c)[0]
              + (log_bounds(active)[0] + (mass - 1) * log_bounds(idle)[0]) / p.r
              + h * (mass - 1 - p.reserve) - h * (mass - 1) / p.r)
    assert p.sigma + mass * fee < charge and mass < p.sigma * p.root
    assert leaf > 1 and log_bounds(p.r)[1] < p.a_upper * log_bounds(leaf)[0]
    return charge - p.sigma - mass * fee


if __name__ == '__main__':
    for slots, params in PARAMETERS.items():
        margin = certify(slots, params)
        print(f'k={slots} r={params.r} a<{float(params.a_upper):.5f} '
              f'parent margin {float(margin):.5g}')
