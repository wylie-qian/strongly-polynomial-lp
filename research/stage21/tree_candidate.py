"""Rational audit of the dormant-expert credit in the recursive price search."""

from fractions import Fraction as F

from check_block_cost import PARAMS, certify_parameters, log_bounds


# Odd branching, charge per probe, strict rational exponent bound.
CERTIFICATES = {
    3: (15059, F(4824489, 10**10), F("54.993")),
    4: (21919, F(10678580, 10**10), F("38.445")),
    5: (50761, F(15033615, 10**10), F("32.782")),
}


def certify(k):
    p = PARAMS[k]
    leaf = certify_parameters(k, p)
    r, sigma, exponent = CERTIFICATES[k]
    c, eta = p.c, p.eta
    fee = F(1, 2**60)
    mass = 1 + p.reserve / (1 - p.rho)
    idle = c / (1-c)
    active = idle / (1+eta)
    credit = c / (3-2*c)

    # A future expert in a regular child retains at least one third.
    assert r * (c/(1-c) + fee) < log_bounds(3)[0]
    assert 0 < credit <= log_bounds(1 + idle / 3)[0]
    assert credit <= -log_bounds(1-c)[1]
    assert 2*idle < 1 and r % 2 == 1
    hit = 1 - (1-p.delta)**k
    good = hit*log_bounds(1+eta)[0] + (1-hit)*log_bounds(1-eta)[0]
    assert p.epsilon + mass*fee < good
    assert p.epsilon + mass*fee < sigma*r/p.transfer + log_bounds(1-eta)[0]
    # Exact finite-height reserve mass can be enlarged to this infinite sum.
    lower = (p.epsilon/2 + mass*log_bounds(1-c)[0]
             + (log_bounds(active)[0] + (mass-1)*log_bounds(idle)[0])/r
             + credit*(mass-1-p.reserve) - credit*(mass-1)/r)
    assert sigma + mass*fee < lower
    assert mass < sigma*p.root
    assert log_bounds(r)[1] < exponent * log_bounds(leaf)[0]
    return r, exponent, float(lower - sigma - mass*fee)


if __name__ == "__main__":
    for k in sorted(CERTIFICATES):
        branching, exponent, margin = certify(k)
        print(f"k={k}  r={branching}  a<{float(exponent):.3f}  "
              f"parent charge slack>{margin*.99:.3g}")
