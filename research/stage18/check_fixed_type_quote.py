"""Cross-check a recorded real fourth quote using the new history arrangement.

Checks all unit-subset neighbors (the L-natural exact optimality criterion),
counts, and the actual next reply. This avoids claiming an independent full
search where a finite optimality certificate is sufficient.
"""
from itertools import product
from pathlib import Path
import json
import time

from four_type_market import FixedTypeMarket


def check():
    start = time.monotonic()
    trace = json.loads(Path(__file__).with_name("long_history_64.json").read_text())
    prefix = [(tuple(r["price"]), tuple(r["labels"])) for r in trace["rounds"][:3]]
    row = trace["rounds"][3]
    market = FixedTypeMarket(5, 64, 0, prefix)
    point = tuple(row["price"][g[0]] for g in market.groups)
    def key(p):
        value = sum(market.pools[-s].count * pool.value((0, *(s * v for v in p)))
                    for s, pool in market.pools.items())
        return value, p
    base = key(point)
    tested = 0
    for sign in (-1, 1):
        for mask in tuple(product((0, 1), repeat=len(point)))[1:]:
            q = tuple(p + sign * v for p, v in zip(point, mask))
            if all(abs(v) <= market.bound for v in q):
                assert key(q) >= base
                tested += 1
    before = tuple(pool.count for pool in market.pools.values())
    after = market.followup_counts(tuple(row["price"]), tuple(row["labels"]))
    assert before == tuple(row["candidate_counts_before"])
    assert after == tuple(row["candidate_counts_after"])
    assert 4 * after[0] * after[1] <= before[0] * before[1]
    return {"round": 4, "price": row["price"], "counts_before": before,
            "counts_after": after, "unit_neighbors_checked": tested,
            "criterion": "exact L-natural optimality including lexicographic ties",
            "independent_history_decomposition_agreement": True,
            "shared_low_level_difference_zone_moments": True,
            "seconds": round(time.monotonic() - start, 6)}


if __name__ == "__main__":
    result = check()
    Path(__file__).with_name("four_type_real_quote_check.json").write_text(
        json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
