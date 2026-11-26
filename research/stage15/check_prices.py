"""Finite integer checks for single-sign cap search, quantization and projection."""

from itertools import product


def instances(n, radius):
    for demand in product(range(radius + 1), repeat=n):
        if any(demand):
            for side in (1, -1):
                yield side, demand


def allowed(instance, prices, labels, denominator=1, gated=False):
    """Prices have a shared denominator. Zero demand marks an absent slot."""
    side, demand = instance
    scores = [(denominator * a - side * p, i)
              for i, (a, p) in enumerate(zip(demand, prices)) if a]
    if not scores:
        return True
    peak = max(score for score, _ in scores)
    return ((gated and peak < 0)
            or all(labels[i] == side for score, i in scores if score == peak))


def price_and_tops(upper, lower, radius):
    prices = []
    overlaps = []
    for i, (u, v) in enumerate(zip(upper, lower)):
        if u and v:
            prices.append(u - v)
            overlaps.append((u + v, i))
        elif u:
            prices.append(2 * (radius + 1))
        elif v:
            prices.append(-2 * (radius + 1))
        else:
            prices.append(0)
    top = max((score for score, _ in overlaps), default=0)
    return tuple(prices), [i for score, i in overlaps if score == top]


def within_caps(instance, upper, lower):
    side, demand = instance
    caps = upper if side == 1 else lower
    return all(a <= cap for a, cap in zip(demand, caps))


def check_caps(n, radius):
    candidates = list(instances(n, radius))
    initial = ((radius,) * n, (radius,) * n)
    todo = [initial]
    seen = {initial}
    branches = 0
    while todo:
        upper, lower = todo.pop()
        prices, tops = price_and_tops(upper, lower, radius)
        active = [c for c in candidates if within_caps(c, upper, lower)]
        if not tops:
            for side, demand in active:
                assert all(2 * a <= side * p for a, p in zip(demand, prices) if a)
            continue
        for labels in product((-1, 1), repeat=n):
            new_upper, new_lower = list(upper), list(lower)
            for i in tops:
                if labels[i] == 1:
                    new_lower[i] -= 1
                else:
                    new_upper[i] -= 1
            assert sum(new_upper) + sum(new_lower) < sum(upper) + sum(lower)
            for candidate in active:
                if allowed(candidate, prices, labels, denominator=2, gated=True):
                    assert within_caps(candidate, new_upper, new_lower)
            state = tuple(new_upper), tuple(new_lower)
            if state not in seen:
                seen.add(state)
                todo.append(state)
            branches += 1
    return len(seen), branches


def check_linear_trace(radius):
    candidates = list(instances(2, radius))
    for k in range(radius + 1):
        extrema = [tuple(max(d[i] for s, d in candidates if s == side) for i in (0, 1))
                   for side in (1, -1)]
        assert extrema == [(radius, radius - k), (radius - k, radius)]
        prices, tops = price_and_tops(*extrema, radius)
        if k == radius:
            assert not tops
        else:
            assert prices == (k, -k)
            candidates = [c for c in candidates
                          if allowed(c, prices, (1, -1), denominator=2, gated=True)]


def check_bucket(width):
    base = width + 1
    count = 0
    for k in range(1, width + 1):
        positive = (1, (base + k, base + 1))
        negative = (-1, (base + width + 1 - k, base + width))
        assert {a // base for _, d in (positive, negative) for a in d} == {1}
        for diff in range(-2 * width, 2 * width + 1):
            prices = (diff, 0)  # real price difference diff/2
            if diff == 2 * (k - 1):
                for hypothesis in (positive, negative):
                    valid = [labels for labels in product((-1, 1), repeat=2)
                             if allowed(hypothesis, prices, labels, denominator=2)]
                    assert valid == [(hypothesis[0],) * 2]
            else:
                labels = (1, -1) if diff < 2 * (k - 1) else (-1, 1)
                assert all(allowed(h, prices, labels, denominator=2) for h in (positive, negative))
            count += 1
    return count


def check_projection():
    cases = 0
    n = 3
    candidates = list(instances(n, 2))
    masks = tuple(product((-1, 1), repeat=n - 1))
    for outside in product(range(-1, 2), repeat=n - 1):
        for t in range(-3, 3):
            for low in masks:
                for high in masks:
                    for candidate in candidates:
                        if (allowed(candidate, outside + (t,), low + (1,), denominator=2)
                                and allowed(candidate, outside + (t + 1,), high + (-1,), denominator=2)):
                            side, demand = candidate
                            assert allowed((side, demand[:-1]), outside, low, denominator=2)
                            cases += 1
    # Endpoints one whole unit apart on a half-integer price grid.
    candidate = (1, (1, 1))
    assert allowed(candidate, (1, 0), (-1, 1), denominator=2)
    assert allowed(candidate, (1, 2), (1, -1), denominator=2)
    assert not allowed((1, (1,)), (1,), (-1,), denominator=2)
    return cases


if __name__ == '__main__':
    cap_counts = [check_caps(n, radius) for n, radius in ((2, 3), (3, 3))]
    for radius in (1, 2, 7, 32):
        check_linear_trace(radius)
    print('reachable cap states, label branches:', cap_counts)
    print('exact midpoint trace lengths:', [1, 2, 7, 32])
    print('quantization cases:', check_bucket(17))
    print('compatible projection cases:', check_projection())
