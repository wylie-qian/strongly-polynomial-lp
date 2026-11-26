"""A deterministic certificate-or-descent oracle for a supplied LP price.

The general algorithm takes a submodular value oracle f with f(empty)=f(V)=0
and -1 <= f <= 1.  It uses only O(n^2) oracle calls, exact arithmetic, and
comparisons.  A convex combination of greedy modular lower bounds is the
returned certificate.  The small finite markets below independently check
the assumptions, every subset lower bound, and all feedback labels.

This is not an efficient general-history counting oracle or a price-selection
algorithm.  Enumerated candidate pools are used only by the test harness.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import product
import json
from pathlib import Path


def greedy_base(value, point):
    """Lovasz subgradient: coordinates sorted in decreasing order."""
    order = sorted(range(len(point)), key=lambda i: (-point[i], i))
    mask, old = 0, value(0)
    gradient = [Fraction(0)] * len(point)
    queried = [(mask, old)]
    for i in order:
        mask |= 1 << i
        new = value(mask)
        gradient[i] = new - old
        old = new
        queried.append((mask, new))
    return tuple(gradient), queried


def certify_or_descend(value, n, full_run=False):
    """Return a verifiable modular certificate or f(S) < -3/8.

    Contract: n >= 1, f(empty)=f(V)=0, range [-1,1], and submodularity.
    They are mathematical assumptions on the oracle, not tested exponentially
    by this algorithm.  `check_case` below checks them only for small examples.

    eta=1/32, T=256*n give U-L <= 1/8.  U is the minimum of actually queried
    chain values.  L=sum(min(0, average_gradient[i])) is a global lower bound.
    full_run=True is used by tests to check the telescoping bound even when
    an earlier certificate or descent direction was already available.
    """
    if not isinstance(n, int) or n < 1:
        raise ValueError("positive explicit ground-set size required")
    eta, limit = Fraction(1, 32), 256 * n
    point = (Fraction(0),) * n
    total_gradient = [Fraction(0)] * n
    total_lovasz = Fraction(0)
    best_set, upper = 0, value(0)
    oracle_calls, bases = 1, []
    for iteration in range(1, limit + 1):
        gradient, queried = greedy_base(value, point)
        oracle_calls += n + 1
        bases.append(gradient)
        for mask, v in queried:
            if v < upper:
                best_set, upper = mask, v
        total_lovasz += sum(g * x for g, x in zip(gradient, point))
        total_gradient = [a + b for a, b in zip(total_gradient, gradient)]
        average = tuple(g / iteration for g in total_gradient)
        lower = sum(min(Fraction(0), g) for g in average)
        # The certificate is sound at any iteration; early descent is an
        # actually evaluated witness and requires no probabilistic guarantee.
        if not full_run and (lower >= Fraction(-1, 2) or upper < Fraction(-3, 8)):
            break
        point = tuple(max(Fraction(0), min(Fraction(1), x - eta * g))
                      for x, g in zip(point, gradient))
    gap_bound = Fraction(n, 1) / (2 * eta * iteration) + 2 * eta
    average_lovasz = total_lovasz / iteration
    assert upper <= average_lovasz
    assert average_lovasz - lower <= gap_bound
    if iteration == limit:
        assert gap_bound == Fraction(1, 8)
        assert upper - lower <= Fraction(1, 8)
    if lower >= Fraction(-1, 2):
        result = "certified"
    else:
        assert upper < Fraction(-3, 8)
        result = "descent"
    return {
        "result": result,
        "iterations": iteration,
        "max_iterations": limit,
        "oracle_calls": oracle_calls,
        "average_gradient": average,
        "lower_bound": lower,
        "queried_upper_bound": upper,
        "witness_mask": best_set,
        "average_lovasz": average_lovasz,
        "regret_gap_bound": gap_bound,
        "greedy_bases": bases,
    }


def winners(word, price, side):
    present = [(a - side * p, i) for i, (a, p) in enumerate(zip(word, price))
               if a is not None]
    peak = max(v for v, _ in present)
    return sum(1 << i for v, i in present if v == peak)


def energy(plus, minus, price):
    def utility(word, side):
        return max(a - side * p for a, p in zip(word, price) if a is not None)
    return (len(minus) * sum(utility(word, 1) for word in plus)
            + len(plus) * sum(utility(word, -1) for word in minus))


def fresh_pool(n, radius):
    return tuple((0, *tail)
                 for tail in product((None, *range(1 - radius, radius)), repeat=n - 1))


def pool_after_history(n, radius, history):
    fresh = fresh_pool(n, radius)
    result = []
    full = (1 << n) - 1
    for side in (1, -1):
        pool = fresh
        for price, labels in history:
            good = sum(1 << i for i, label in enumerate(labels) if label == side)
            pool = tuple(word for word in pool if not winners(word, price, side) & (full ^ good))
        result.append(pool)
    return tuple(result)


def market_oracle(plus, minus, price):
    """Exact demand-count identity; no trial price optimization involved."""
    if not plus or not minus:
        raise ValueError("both candidate pools must be nonempty")
    wp = [winners(a, price, 1) for a in plus]
    wm = [winners(a, price, -1) for a in minus]
    full = (1 << len(price)) - 1

    @lru_cache(maxsize=None)
    def value(mask):
        all_plus_in = sum(not w & (full ^ mask) for w in wp)
        any_minus_in = sum(bool(w & mask) for w in wm)
        return Fraction(any_minus_in, len(minus)) - Fraction(all_plus_in, len(plus))

    return value, wp, wm


def anchored_direction(mask, n, target=0):
    """Translate +1_S into a normalized +/- direction avoiding the anchor."""
    if mask & (1 << target):
        return -1, tuple(i for i in range(n) if not mask & (1 << i))
    return 1, tuple(i for i in range(n) if mask & (1 << i))


def rational_data(value):
    if isinstance(value, Fraction):
        return str(value)
    if isinstance(value, dict):
        return {k: rational_data(v) for k, v in value.items()}
    if isinstance(value, (tuple, list)):
        return [rational_data(v) for v in value]
    return value


def check_case(name, plus, minus, price, full_run=False):
    n, full = len(price), (1 << len(price)) - 1
    value, wp, wm = market_oracle(plus, minus, price)
    values = [value(mask) for mask in range(1 << n)]
    assert values[0] == values[full] == 0
    assert all(-1 <= v <= 1 for v in values)
    for a in range(1 << n):
        for b in range(1 << n):
            assert values[a] + values[b] >= values[a & b] + values[a | b]
    start, pairs = energy(plus, minus, price), len(plus) * len(minus)
    for mask in range(1 << n):
        neighbor = tuple(p + int(bool(mask & (1 << i))) for i, p in enumerate(price))
        assert Fraction(energy(plus, minus, neighbor) - start, pairs) == values[mask]
        sign, coordinates = anchored_direction(mask, n)
        normalized = tuple(p + sign * int(i in coordinates) for i, p in enumerate(price))
        assert normalized[0] == 0
        assert energy(plus, minus, normalized) == energy(plus, minus, neighbor)
    result = certify_or_descend(value, n, full_run=full_run)
    # Independently verify each claimed greedy base, not only the average.
    for gradient in result["greedy_bases"]:
        assert sum(gradient) == 0
        assert sum(max(0, g) for g in gradient) <= 1
        assert sum(g * g for g in gradient) <= 4
        for mask in range(1 << n):
            assert sum(g for i, g in enumerate(gradient) if mask & (1 << i)) <= values[mask]
    average = result["average_gradient"]
    for mask in range(1 << n):
        modular = sum(g for i, g in enumerate(average) if mask & (1 << i))
        assert result["lower_bound"] <= modular <= values[mask]
    worst = Fraction(0)
    for good in range(1 << n):
        retained_plus = sum(not w & (full ^ good) for w in wp)
        retained_minus = sum(not w & good for w in wm)
        ratio = Fraction(retained_plus * retained_minus, pairs)
        assert values[good] == 1 - Fraction(retained_plus, len(plus)) - Fraction(retained_minus, len(minus))
        if result["result"] == "certified":
            assert ratio <= Fraction(9, 16)
        worst = max(worst, ratio)
    if result["result"] == "descent":
        assert values[result["witness_mask"]] < Fraction(-3, 8)
    base_count = len(result.pop("greedy_bases"))
    result.update({
        "name": name,
        "dimension": n,
        "candidate_counts": [len(plus), len(minus)],
        "price": price,
        "all_subset_checks": 1 << n,
        "all_feedback_checks": 1 << n,
        "verified_greedy_bases": base_count,
        "exact_minimum_direction": min(values),
        "worst_pair_retention": worst,
        "anchored_witness_direction": anchored_direction(result["witness_mask"], n),
    })
    return result


def run():
    # This explicit one-word market needs more than one greedy base to certify
    # p=0, despite being an exact minimum.  It exercises the convex mixture.
    tied = ((0, 0, 0, 0),)
    cases = [check_case("tied singleton pools: dual mixture", tied, tied, (0, 0, 0, 0)),
             check_case("tied singleton pools: full regret check", tied, tied,
                        (0, 0, 0, 0), full_run=True)]
    assert cases[0]["iterations"] > 1 and cases[0]["result"] == "certified"
    nonoptimal_accepted = False
    for n, radius in ((3, 3), (4, 2), (5, 2)):
        history = [((0,) * n, tuple(1 if i < 2 else -1 for i in range(n)))]
        plus, minus = pool_after_history(n, radius, history)
        grid = [(0, *tail) for tail in product(range(1 - radius, radius), repeat=n - 1)]
        best = min(grid, key=lambda p: (energy(plus, minus, p), p))
        optimum = energy(plus, minus, best)
        cases.append(check_case(f"history pool n={n}: optimum", plus, minus, best))
        for price in grid:
            if energy(plus, minus, price) > optimum:
                value, _, _ = market_oracle(plus, minus, price)
                if min(value(s) for s in range(1 << n)) >= Fraction(-1, 4):
                    case = check_case(f"history pool n={n}: nonoptimal accepted", plus, minus, price)
                    assert case["result"] == "certified"
                    cases.append(case)
                    nonoptimal_accepted = True
                    break
        worst = min(grid, key=lambda p: min(market_oracle(plus, minus, p)[0](s)
                                           for s in range(1 << n)))
        cases.append(check_case(f"history pool n={n}: poor proposal", plus, minus, worst))
    assert nonoptimal_accepted
    assert any(c["result"] == "descent" for c in cases)
    # A unit-descent policy can take exponentially many steps in log(radius),
    # even for one expert on each side: F(0,p)=|H-p|.  This does not rule out
    # line search or a different price generator; it isolates the missing step.
    height = 2**40
    plus, minus = ((0, height),), ((0, -height),)
    for price in (0, 1, height - 1, height, height + 1):
        assert energy(plus, minus, (0, price)) == abs(height - price)
    cold = market_oracle(plus, minus, (0, 0))[0]
    assert cold(1 << 1) == -1
    return rational_data({
        "scope": "conditional deterministic O(n^2 EO) price certificate or strong unit descent; no general-history EO bound",
        "randomized": False,
        "step_size": "1/32",
        "max_iterations": "256*n",
        "duality_gap_at_limit": "1/8",
        "accepted_pair_retention_bound": "9/16",
        "declined_proposal_descent": "f(S) < -3/8",
        "cases": cases,
        "total_feedback_checks": sum(c["all_feedback_checks"] for c in cases),
        "total_verified_greedy_bases": sum(c["verified_greedy_bases"] for c in cases),
        "unit_descent_obstruction": {
            "one_candidate_each_side": True,
            "positive_word": [0, height],
            "negative_word": [0, -height],
            "energy": "F(0,p)=abs(H-p)",
            "unit_steps_from_zero_to_minimum": height,
            "cold_unit_energy_difference": -1,
            "scope": "blocks a step-count claim for repeated unit descent, not other price-generation methods",
        },
    })


if __name__ == "__main__":
    result = run()
    Path(__file__).with_name("submodular_certificate_checks.json").write_text(
        json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result, indent=2, sort_keys=True))
