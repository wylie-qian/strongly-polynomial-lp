"""Exact costs of the funded searches, using the direct per-node charge."""
from fractions import Fraction as F
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from research.stage23.rates import WIDE, SEVEN, TAIL, local_certificates
from check_block_cost import PARAMS, certify_parameters, log_bounds

PARAMETERS = {**PARAMS, **WIDE}
MIXED = ((7, 32768, F("29.445274")), (6, 1024, F(1)), (5, 128, F("0.1")))
BITS = ((7, 4096, F("27.813998")), (6, 128, F(1)), (5, 128, F(1)), (4, 128, F(1)))


def ledger(groups, *, bits, calibration):
    prefix = F(4)
    peak, total, credit = F(81, 4), F(89, 4), F(0)
    for slots, blocks, quota in groups:
        p = PARAMETERS[slots]
        credit += quota / p.a_upper
        prefix += quota
        scan = slots + 5 + 80*quota/blocks
        foreground = max(scan, slots + (7 if bits else 3))
        peak = max(peak, foreground)
        total = max(total, 2 + prefix + foreground)
    total = max(total, 2 + prefix + calibration)
    assert credit > 1 and peak <= 23
    return prefix, total, peak, credit


def main():
    local_certificates()
    for slots in (4, 5, 6, 7):
        p = PARAMETERS[slots]
        certify_parameters(slots, p)
        fee = F(1, 2**60)
        mass = 1 + p.reserve/(1-p.rho)
        hit = 1-(1-p.delta)**slots
        plus, minus = log_bounds(1+p.eta)[0], log_bounds(1-p.eta)[0]
        assert p.epsilon+mass*fee < hit*plus+(1-hit)*minus
        assert p.epsilon+mass*fee < p.sigma*p.r/p.transfer+minus
        assert p.c/F(2**96) <= (1-p.c)*p.eta*fee/2
    assert all(PARAMETERS[k-1].rho <= PARAMETERS[k].rho for k in (5, 6, 7))
    for name, groups, bit, cal, expected in (
        ("original calibration mixed", SEVEN, False, 13, "49.528231"),
        ("original calibration market bits", TAIL, True, 13, "49.538342"),
        ("new calibration mixed", MIXED, False, 11, "47.545274"),
        ("new calibration market bits", BITS, True, 11, "47.813998"),
    ):
        q, t, peak, credit = ledger(groups, bits=bit, calibration=cal)
        assert t == F(expected) and peak == F("20.25")
        print(f"{name}: queries={q} full={t} peak={peak} credit={credit}")


if __name__ == "__main__":
    main()
