"""Exact local certificates and fixed-budget query/work tradeoffs for Stage 23."""

from dataclasses import dataclass
from fractions import Fraction as F
from pathlib import Path
import sys

STAGE21 = Path(__file__).resolve().parents[1] / "stage21"
sys.path.insert(0, str(STAGE21))
from check_block_cost import PARAMS, Parameters, certify_parameters, log_bounds
from tree_candidate import CERTIFICATES, certify as certify_dormant


# A row stores delta, sqrt(boost), eta, regular fanout, investment, reserve,
# future-pivot decay, transfer cap, heavy charge, node charge, root coefficient,
# and the strict tree exponent upper bound. Decimal strings denote rationals.
WIDE = {
    6: Parameters(F(319, 2500), F(429, 200), F(805, 16384), 143635,
                  F(7654847, 2**40), F(17327, 10000), F(697, 1000), F(443963, 100),
                  F(46083399, 10**10), F(169969227, 10**11), 3956, F('30.84008')),
    7: Parameters(F(279, 2500), F(2143, 1000), F(637, 16384), 432321,
                  F(1271635, 2**39), F(21761, 10000), F(7961, 10000), F(83764, 5),
                  F(41622367, 10**10), F(170034487, 10**11), 6868, F('30.52823')),
}
RATE = {k: entry[2] for k, entry in CERTIFICATES.items()} | {k: p.a_upper for k, p in WIDE.items()}
FANOUT = {k: entry[0] for k, entry in CERTIFICATES.items()} | {k: p.r for k, p in WIDE.items()}
GAMMA = {k: F(n, 100) for k, n in ((3, 22), (4, 28), (5, 32), (6, 36), (7, 38))}


@dataclass(frozen=True)
class Row:
    name: str
    bit: bool
    quotas: tuple  # (slot count, one thousand times the block's query exponent)


ROWS = (
    Row('mixed-joint', False, ((5,15529),(5,12424),(5,9939),(4,9189),(4,6892))),
    Row('mixed-fewer-calls', False, ((5,16000),(5,12990),(4,12370),(4,9490))),
    Row('mixed-intermediate', False, ((6,13900),(6,11580),(5,10980),(6,7820),(5,7220))),
    Row('bits-joint', True, ((5,15592),(5,12473),(5,9979),(4,9062),(3,8063))),
    Row('bits-fewer-calls', True, ((6,13700),(6,11550),(6,9730),(6,8200),(5,7900))),
    Row('bits-intermediate', True, ((5,15603),(5,12482),(5,9986),(4,9069),(4,6802))),
    Row('bits-low-work', True, ((6,13401),(6,11167),(5,10566),(5,8453),(5,6737),(5,5416))),
)


def local_certificates():
    for k in CERTIFICATES:
        certify_dormant(k)
    for k, p in WIDE.items():
        phi = certify_parameters(k, p)
        mass = 1 + p.reserve/(1-p.rho)
        hit = 1-(1-p.delta)**k
        fee = F(1, 2**60)
        plus, minus = log_bounds(1+p.eta)[0], log_bounds(1-p.eta)[0]
        assert p.epsilon+mass*fee < hit*plus+(1-hit)*minus
        assert p.epsilon+mass*fee < p.sigma*p.r/p.transfer+minus
        lower = {6: F('30.84007'), 7: F('30.52822')}[k]
        assert lower*log_bounds(phi)[1] < log_bounds(p.r)[0]
    for k, gamma in GAMMA.items():
        assert 2**(k*gamma.denominator) < FANOUT[k]**gamma.numerator
        assert 2**(k+1) < FANOUT[k]


def audit(row):
    query = sum(F(q, 1000) for _, q in row.quotas)
    # The input calibration model, epochs, edge costs and cold rebuilds are
    # inherited from Stage 22. Neither long-root padding nor speculation is free.
    total = max(F(89, 4), 15+query, 7+query)
    peak = F(81, 4)
    prefix = credit = F(0)
    for i, (k, q) in enumerate(row.quotas):
        x = F(q, 1000)
        ell = x-4
        assert ell > 0
        credit += ell/RATE[k]
        tail = query-prefix-x
        gamma = GAMMA[k] if i+1 < len(row.quotas) else F(0)
        ordinary = (k-1)*ell
        if row.bit:
            g = k//2
            ordinary = max(ordinary+F(4, k-g), 4+g*ell)
        groups = k+1
        per_frame = groups+ordinary
        total = max(total, 2+prefix+4+ell+per_frame)
        prefix += x
        # The goods-only solver costs N^(k+7) even with wide prices paid bitwise.
        # Both models also pay for a price, rank insertion and representative scan.
        price = k+7
        scan = groups+4*row.bit
        total = max(total, 2+prefix+price, 2+prefix+scan)
        peak = max(peak, price, scan, per_frame+gamma*ell-tail)
    assert credit > 1 and peak <= 23
    return query, total, peak, credit


# (arity, number of independent short roots, total ordinary exponent).
SEVEN = ((7, 4096, F('30.528231')),)
TAIL = ((7, 4096, F('29.538342')), (6, 128, F(1)))


def repeated_cost(groups, *, bit, width=4):
    prefix = F(6)  # at most O(N^2 B) exceptional repeats for any fixed circuit
    peak, total, credit = F(81, 4), F(89, 4), F(0)
    for k, count, quota in groups:
        ell = quota/count
        credit += quota/RATE[k]
        prefix += quota
        # 80 also covers a double enumeration of at most 36 directions.
        scan = k+1+width+80*ell
        foreground = max(scan, k+(7 if bit else 3))
        peak = max(peak, foreground)
        total = max(total, 2+prefix+foreground)
    total = max(total, 15+prefix)
    assert credit > 1 and peak <= 23
    return prefix, total, peak, credit


def main():
    local_certificates()
    for row in ROWS:
        query, total, peak, credit = audit(row)
        print(row.name, 'Q', query, 'T', total, 'peak', peak, 'leaf credit', credit)
    for name, groups, bit, width in (('seven mixed', SEVEN, False, 4),
                                    ('seven bits', SEVEN, True, 4),
                                    ('tail bits', TAIL, True, 4),
                                    ('tail quadratic', TAIL, True, 8)):
        print(name, 'Q, T, peak, credit', *repeated_cost(groups, bit=bit, width=width))


if __name__ == '__main__':
    main()
