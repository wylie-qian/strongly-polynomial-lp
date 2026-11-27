"""Exact prefix costs for the new calibration, funding and market schedules."""

from fractions import Fraction as F
from math import ceil
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage25.charge import TREES, certify


SLOTS = (7, 6, 5, 4)
BASE_MIXED = F("47.545274")
BASE_MARKET_BITS = F("47.813998")
CASES = (
    ("stage25", F("9.25001"), F("0.00004"), F("27.993050661"), F("45.9931")),
    ("fewer_blocks", F("9.251"), F("0.01"), F("27.985931551"), F("45.996")),
    ("soda_2024", F("9.501"), F("0.001"), F("28.191488924"), F("46.192489")),
)


def certified_schedule(slots, quotas, calibration, scan_allowance, stated):
    credit = sum(q / TREES[k].exponent for k, q in zip(slots, quotas, strict=True))
    assert credit > 1
    prefix = 4
    peak = F(81, 4)
    mixed_time = bit_time = F(89, 4)
    blocks = []
    for k, q in zip(slots, quotas, strict=True):
        count = ceil((k+1)*q/scan_allowance)
        blocks.append(count)
        local = q/count
        scan = k+5+(k+1)*local
        assert k+5 < scan <= k+5+scan_allowance
        prefix += q
        # Mixed can retain the existing goods-only flow. The new deterministic
        # bit flow uses k+5+o(1), absorbed in the strict positive scan margin.
        mixed_work = max(scan, k+3)
        bit_work = scan
        mixed_time = max(mixed_time, 2+prefix+mixed_work)
        bit_time = max(bit_time, 2+prefix+bit_work)
        peak = max(peak, mixed_work, bit_work)
    mixed_time = max(mixed_time, 2+prefix+calibration)
    bit_time = max(bit_time, 2+prefix+calibration)
    assert mixed_time == bit_time <= stated and peak == F(81, 4) and peak < 23
    return {"slots": list(slots), "quotas": list(map(str, quotas)), "blocks": blocks,
            "blocks_total": sum(blocks), "leaf_credit": str(credit),
            "queries_per_epoch": str(prefix), "calibration": str(calibration),
            "mixed_total": str(mixed_time), "market_bit_total": str(bit_time),
            "reported": str(stated), "worst_quote": str(peak),
            "mixed_gain_at_reported_bound": str(BASE_MIXED-stated),
            "market_bit_gain_at_reported_bound": str(BASE_MARKET_BITS-stated)}


def checks():
    for k in SLOTS:
        certify(TREES[k])
    assert all(TREES[k-1].decay <= TREES[k].decay for k in SLOTS[:-1])
    rates = [TREES[k].exponent for k in SLOTS]
    assert rates == sorted(rates)
    best_tail = (F(1), F(1), F(3, 4))
    remaining = 1 - sum(q/r for q, r in zip(best_tail, rates[1:], strict=True))
    limit = 18 + rates[0]*remaining
    assert F("45.9930744704") < limit < F("45.9930744705")
    reports = {}
    for name, calibration, allowance, seven_quota, upper in CASES:
        quotas = (seven_quota, F(1), F(1), 10 + allowance - calibration)
        report = certified_schedule(SLOTS, quotas, calibration, allowance, upper)
        assert F(report["mixed_total"]) == 18 + allowance + seven_quota
        reports[name] = report
    fewer_quotes = certified_schedule((7, 6, 5), (F("29.2864217"), F(1), F(1, 4)),
                                      F("9.251"), F("0.001"), F("47.287422"))
    assert F(fewer_quotes["queries_per_epoch"]) == F("34.5364217") < F("34.545274")
    assert F(fewer_quotes["mixed_total"]) == F("47.2874217")
    reports["fewer_quotes"] = fewer_quotes
    assert reports["stage25"]["blocks_total"] == 6017365
    assert reports["fewer_blocks"]["blocks_total"] == 24069
    assert min(BASE_MIXED, BASE_MARKET_BITS) - CASES[0][-1] >= 1
    return {"schedule_limit_not_claimed_as_an_attained_bound": str(limit),
            "certificates": reports}


if __name__ == "__main__":
    print(json.dumps(checks(), indent=2))
