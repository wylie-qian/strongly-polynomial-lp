"""Certify a supplied grouped price without running a price minimizer.

The certificate checks all upward/downward unions of old response classes.
Submodularity and class symmetry make this sufficient even when the next
reply splits an old class.  It does not assert that a cache proposal passes.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
from four_type_market import FixedTypeMarket
from real_trace import add_spreads, balanced_price


def grouped_cache_quote(market, edges):
    """Propose an integer class-constant price from cached minor differences.

    Contract old history classes before minimizing the spread.  Integer
    rounding and clipping are explicit proposal steps, not market-optimality
    claims.  Call certify_price on the returned price before relying on it.
    """
    owner = {market.target: 0}
    for i, group in enumerate(market.groups, start=1):
        owner.update((j, i) for j in group)
    contracted = {}
    for (u, v), weight in edges.items():
        key = owner[u], owner[v]
        if key not in contracted or contracted[key] < weight:
            contracted[key] = weight
    spread, raw = balanced_price(contracted, len(market.groups) + 1)
    normalized = tuple(x - raw[0] for x in raw)
    rounded = tuple(round(x) for x in normalized)
    clipped = tuple(max(-market.bound, min(market.bound, x)) for x in rounded)
    price = tuple(clipped[owner[j]] for j in range(market.n))
    assert price[market.target] == 0
    assert all(normalized[owner[v]] >= normalized[owner[u]] + w - spread
               for (u, v), w in edges.items())
    return price, spread


def certify_price(market, price, slack=Fraction(1, 2)):
    """Return a fully exact local-energy certificate for one proposed price.

    Prices must be integer, anchored at zero, class-constant and in the
    standard single-anchor box.  The tested neighbors can be one unit beyond
    that box: the market objective is defined there as well.
    """
    price = tuple(price)
    if len(price) != market.n or not all(isinstance(x, int) for x in price):
        raise ValueError("one integer price per coordinate is required")
    if price[market.target] != 0:
        raise ValueError("anchor price must be normalized to zero")
    if any(abs(x) > market.bound for x in price):
        raise ValueError("clip a proposal to the anchored price box first")
    if any(price[j] != price[g[0]] for g in market.groups for j in g):
        raise ValueError("proposal splits an old response class")
    if not 0 <= slack < 1:
        raise ValueError("a progress certificate needs 0 <= slack < 1")
    pcount, mcount = (market.pools[s].count for s in (1, -1))
    if not pcount or not mcount:
        raise ValueError("the target is already decided, or the history is inconsistent")
    pair_count = pcount * mcount
    point = tuple(price[g[0]] for g in market.groups)

    @lru_cache(maxsize=None)
    def energy(values):
        return sum(market.pools[-s].count * pool.value((0, *(s * x for x in values)))
                   for s, pool in market.pools.items())

    start = energy(point)
    best_delta, best_sign, best_groups = 0, 0, ()
    calls = 0
    for mask in product((0, 1), repeat=len(point)):
        if not any(mask):
            continue
        for sign in (-1, 1):
            neighbor = tuple(x + sign * chosen for x, chosen in zip(point, mask))
            delta = energy(neighbor) - start
            calls += 1
            if delta < best_delta:
                best_delta, best_sign = delta, sign
                best_groups = tuple(i for i, chosen in enumerate(mask) if chosen)
    accepted = best_delta * slack.denominator >= -slack.numerator * pair_count
    return {
        "price": list(price),
        "class_sizes": list(market.sizes),
        "candidate_counts": [pcount, mcount],
        "objective": start,
        "unit_directions_checked": calls,
        "minimum_delta": best_delta,
        "minimum_delta_over_pairs": str(Fraction(best_delta, pair_count)),
        "witness_direction": {
            "sign": best_sign,
            "group_indices": list(best_groups),
            "physical_coordinates": sorted(j for i in best_groups for j in market.groups[i]),
        },
        "allowed_slack": str(slack),
        "accepted": accepted,
        "guaranteed_pair_retention_if_accepted": str((1 + slack) ** 2 / 4),
    }


def check_real_four_type_prefix():
    fixed = json.loads(Path(__file__).with_name("stationary_four_type.json").read_text())
    trace = json.loads(Path(__file__).with_name("long_history_64.json").read_text())
    n, radius, target = trace["dimension"], trace["declared_radius"], 0
    history = [(tuple(p), tuple(z)) for p, z in fixed["prefix"]]
    market = FixedTypeMarket(n, radius, target, history)
    cached_price = tuple(fixed["probes"][0]["price"])
    proxy_rows = [(side, dict(row)) for side, row in fixed["probes"][0]["proxy_rows"]]
    edges = {}
    add_spreads(edges, proxy_rows)
    generated, spread = grouped_cache_quote(market, edges)
    assert generated == cached_price and spread == 0
    exact_price = tuple(trace["rounds"][3]["price"])
    cached = certify_price(market, cached_price)
    optimum = certify_price(market, exact_price)
    assert not cached["accepted"]
    assert optimum["accepted"] and optimum["minimum_delta"] == 0

    nonoptimal = None
    for j in range(1, n):
        trial = list(exact_price)
        trial[j] += 1
        checked = certify_price(market, trial)
        if checked["accepted"] and checked["objective"] > optimum["objective"]:
            nonoptimal = checked
            break
    assert nonoptimal is not None

    cached_reply = tuple(fixed["probes"][0]["labels"])
    stalled = FixedTypeMarket(n, radius, target, [*history, (cached_price, cached_reply)])
    rejected_at_fixed_point = certify_price(stalled, cached_price)
    assert not rejected_at_fixed_point["accepted"]
    after = stalled.followup_counts(cached_price, cached_reply)
    assert after == tuple(stalled.pools[s].count for s in (1, -1))
    return {
        "cache_proposal_before_first_graph_query": cached,
        "canonical_price_on_same_history": optimum,
        "nonoptimal_price_accepted": nonoptimal,
        "cache_proposal_at_fixed_point": rejected_at_fixed_point,
        "scope": "Actual cold LP labels, with declared demand radius 64 as in long_history_64.json.",
    }


def check_split_replies():
    n, radius, target = 5, 3, 0
    history = [((0,) * n, (1, 1, -1, -1, -1))]
    market = FixedTypeMarket(n, radius, target, history)
    # An edge inside one old class is a self-loop after contraction.  It
    # imposes a spread of five; it cannot be satisfied by splitting that class.
    contracted_price, spread = grouped_cache_quote(market, {(2, 3): 5, (3, 2): -5})
    assert spread == 5 and contracted_price == (0,) * n
    price = market.quote()
    certified = certify_price(market, price)
    assert certified["accepted"]
    pcount, mcount = certified["candidate_counts"]
    result = {"certificate": certified, "reply_checks": 0,
              "old_class_split_reply_checks": 0, "worst_retention": "0",
              "same_class_self_loop_spread": str(spread)}
    worst = Fraction(0)
    for reply in product((-1, 1), repeat=n):
        after = market.followup_counts(price, reply)
        retention = Fraction(after[0] * after[1], pcount * mcount)
        assert retention <= Fraction(9, 16)
        worst = max(worst, retention)
        result["reply_checks"] += 1
        if any(len({reply[j] for j in group}) > 1 for group in market.groups):
            result["old_class_split_reply_checks"] += 1
    result["worst_retention"] = str(worst)
    assert result["old_class_split_reply_checks"] > 0
    return result


def main():
    result = {
        "four_type_real_prefix": check_real_four_type_prefix(),
        "all_replies_including_class_splits": check_split_replies(),
        "algorithmic_scope": "An acceptance certificate for a supplied price; not a universal polynomial-time price generator.",
    }
    path = Path(__file__).with_name("selector_checks.json")
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
