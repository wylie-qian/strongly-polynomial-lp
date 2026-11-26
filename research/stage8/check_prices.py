"""Exact small tests for the fixed oracle and the transcript code in prices.md."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod


def grids(steps, size):
    return [set(range(d, (size + 1) * d, d)) for d in steps]


def radius_labels(choices, y, radius, bit):
    labels = []
    double = []
    for i, available in enumerate(choices):
        plus = y[i] + radius in available
        minus = y[i] - radius in available
        if plus and minus:
            double.append(i)
            labels.append(-1 if bit else 1)
        else:
            labels.append(-1 if minus else 1)
    assert len(double) <= 1
    return tuple(labels), double


def extrema(p, y):
    radius = max(abs(u - v) for u, v in zip(p, y))
    positive = [i for i in range(len(p)) if p[i] - y[i] == radius]
    negative = [i for i in range(len(p)) if y[i] - p[i] == radius]
    return radius, positive, negative


def fixed_oracle(choices, p, y):
    radius, positive, negative = extrema(p, y)
    if not radius or not negative:
        return (1,) * len(p)
    if not positive:
        return (-1,) * len(p)
    labels = []
    for i, available in enumerate(choices):
        low, high = y[i] - radius, y[i] + radius
        labels.append(-1 if low in available and (high not in available or p[i] == low) else 1)
    return tuple(labels)


def encode(choices, p, y, known):
    t, positive, negative = extrema(p, y)
    if not t or not negative:
        return ('plus',)
    if not positive:
        return ('minus',)
    _, double = radius_labels(choices, y, t, 0)
    bit = int(bool(double) and p[double[0]] == y[double[0]] - t)
    if any(i in known for i in positive + negative):
        return ('old', bit)
    return ('new', positive[0], negative[0], bit)


def decode(choices, y, known, message):
    tag = message[0]
    if tag in ('plus', 'minus'):
        return (1 if tag == 'plus' else -1,) * len(y)
    if tag == 'old':
        radius = max(abs(value - y[i]) for i, value in known.items())
    else:
        i, j = message[1:3]
        assert i not in known and j not in known and i != j
        pairs = [(a, b) for a in choices[i] for b in choices[j] if a + b == y[i] + y[j]]
        (a, b), = pairs
        known[i], known[j] = a, b
        radius = a - y[i]
        assert radius == y[j] - b > 0
    return radius_labels(choices, y, radius, message[-1])[0]


def check_step(choices, p, y, known, counts):
    reply = fixed_oracle(choices, p, y)
    t, positive, negative = extrema(p, y)
    if t >= 1:
        assert all(reply[i] == 1 for i in positive)
        assert all(reply[i] == -1 for i in negative)
    message = encode(choices, p, y, known)
    assert decode(choices, y, known, message) == reply
    assert all(p[i] == k for i, k in known.items())
    counts[message[0]] += 1
    if message[0] in ('old', 'new'):
        counts['exception minus bit'] += message[-1]
    return message[0]


def check_family(choices, counts):
    dimensions = len(choices)
    for left, right in combinations(choices, 2):
        assert len({a + b for a in left for b in right}) == len(left) * len(right)
    radius_set = {Fraction(0), Fraction(1, 2), Fraction(1), Fraction(7, 3)}
    for available in choices:
        radius_set.update(Fraction(abs(a - b), 2) for a, b in combinations(available, 2))
    for p in product(*(sorted(a) for a in choices)):
        for radius in sorted(radius_set):
            for signs in product((-1, 0, 1), repeat=dimensions):
                y = tuple(x - radius * h for x, h in zip(p, signs))
                known = {}
                check_step(choices, p, y, known, counts)
                if known:
                    assert check_step(choices, p, y, known, counts) == 'old'
    return prod(len(a) for a in choices)


def main():
    counts = Counter()
    centers = sum(check_family(grids(steps, size), counts) for steps, size in [
        ([3], 2), ([10, 11, 12], 3), ([5, 7], 4),
    ])
    # A four-coordinate trajectory from unknown to partly known to fully known.
    choices = grids([9, 10, 11, 12], 2)
    p = tuple(min(c) for c in choices)
    known = {}
    tags = []
    for offsets in [(1, -1, 0, 0), (0, 0, -2, 2), (3, -3, -3, 3)]:
        y = tuple(x - h for x, h in zip(p, offsets))
        tags.append(check_step(choices, p, y, known, counts))
    assert tags == ['new', 'new', 'old'] and len(known) == 4
    assert counts['exception minus bit'] > 0
    print('price families:', centers, 'exhaustively iterated centers; four-coordinate trajectory:', tags)
    print('reply checks:', sum(counts[k] for k in ('plus', 'minus', 'old', 'new')), dict(sorted(counts.items())))


if __name__ == '__main__':
    main()
