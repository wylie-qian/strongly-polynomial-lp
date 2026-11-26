"""Exact finite checks for the one-sided and quarter-visibility bounds."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random


TAU = 2


def groups(p, y):
    w = [a - b for a, b in zip(p, y)]
    hi, lo = max(w), min(w)
    upper = tuple(i for i, value in enumerate(w) if hi - value <= TAU)
    lower = tuple(i for i, value in enumerate(w) if value - lo <= TAU)
    return hi - lo <= 2 * TAU, upper, lower


def center_at_query(choices, y, gap, i, j):
    pairs = [(a, b) for a, b in product(choices[i], choices[j])
             if abs((a-b) - (y[i]-y[j])) <= gap]
    (pair,) = pairs
    return pair


def center_near(choices, i, estimate, gap):
    (value,) = [a for a in choices[i] if abs(a-estimate) <= gap]
    return value


def reply_data(p, y, permutation):
    hit, upper, lower = groups(p, y)
    if hit:
        return 'hit', None, None
    if len(upper) >= 2:
        return 'upper', upper, tuple(1 if i in upper else -1 for i in range(len(y)))
    if len(lower) >= 2:
        return 'lower', lower, tuple(-1 if i in lower else 1 for i in range(len(y)))
    for k, mask in enumerate(permutation, 1):
        if mask[upper[0]] == 1 and mask[lower[0]] == -1:
            return 'single', k, mask
    raise AssertionError('no separating mask')


def encode(data, known):
    tag, payload, _ = data
    if tag in ('upper', 'lower'):
        payload = tuple(i for i in payload if i not in known)
    return tag, payload


def decode(choices, y, known, message, permutation):
    tag, payload = message
    if tag == 'hit':
        a, _ = center_at_query(choices, y, 2*TAU, 0, 1)
        p = tuple(center_near(choices, i, y[i]+a-y[0], 2*TAU) for i in range(len(y)))
        return p
    if tag == 'single':
        return permutation[payload-1]
    if len(payload) >= 2:
        i, j = payload[:2]
        a, _ = center_at_query(choices, y, TAU, i, j)
        anchor = a-y[i]
    else:
        values = [a-y[i] for i, a in known.items()]
        anchor = (max if tag == 'upper' else min)(values)
    for i in payload:
        known[i] = center_near(choices, i, y[i]+anchor, TAU)
    known_w = {i: a-y[i] for i, a in known.items()}
    extreme = (max if tag == 'upper' else min)(known_w.values())
    inside = {i for i, w in known_w.items() if abs(extreme-w) <= TAU}
    sign = 1 if tag == 'upper' else -1
    return tuple(sign if i in inside else -sign for i in range(len(y)))


def test_oracle():
    choices = [tuple(16*k*d for k in (1, 2)) for d in (9, 10, 11, 12)]
    centers = list(product(*choices))
    masks = list(product((-1, 1), repeat=4))
    prices = set()
    for p in centers:
        for offsets in product((-5, 0, 1, F(5, 2), 6), repeat=4):
            prices.add(tuple(a-b for a, b in zip(p, offsets)))
    # Each key records center-independent public geometry for every candidate.
    rng = Random(20261126)
    tables, counts = {}, Counter()
    known_by_center = {p: {} for p in centers}
    for y in sorted(prices):
        key = tuple(groups(p, y) for p in centers)
        if key not in tables:
            tables[key] = tuple(rng.sample(masks, len(masks)))
        permutation = tables[key]
        assert sum(hit for hit, _, _ in key) <= 1
        for p, (_, upper, lower) in zip(centers, key):
            data = reply_data(p, y, permutation)
            tag, payload, labels = data
            if tag != 'hit':
                assert all(labels[i] == 1 for i in upper) and all(labels[i] == -1 for i in lower)
            # Test histories with no known coordinates and all previous reveals.
            for known in ({}, known_by_center[p]):
                message = encode(data, known)
                if tag in ('upper', 'lower'):
                    counts['new indices '+str(len(message[1]))] += 1
                answer = decode(choices, y, known, message, permutation)
                assert answer == (p if tag == 'hit' else labels)
                assert all(v == p[i] for i, v in known.items())
            counts[tag] += 1
    # Previous member is near the maximum, a new member is the strict maximum.
    p = centers[0]
    known = {0: p[0]}
    y = tuple(a-b for a,b in zip(p, (4, 6, -2, -3)))
    data = reply_data(p, y, masks)
    assert data[:2] == ('upper', (0, 1)) and encode(data, known) == ('upper', (1,))
    assert decode(choices, y, known, encode(data, known), masks) == data[2]
    assert known[1] == p[1]
    print('visibility:', len(prices), 'prices;', len(tables), 'types;', dict(sorted(counts.items())))


def test_binary_search():
    nchecks = 0
    for radius in range(1, 11):
        for p in product(range(1, radius+1), repeat=2):
            for true_sign in (-1, 1):
                states = [(1-radius, radius-1, 0)]
                while states:
                    left, right, depth = states.pop()
                    assert left <= p[0]-p[1] <= right
                    a = (left+right)//2
                    y = (max(a, 0), max(-a, 0))
                    w = [u-v for u, v in zip(p, y)]
                    extreme = (max if true_sign == 1 else min)(w)
                    active = [i for i, value in enumerate(w) if value == extreme]
                    for z in product((-1, 1), repeat=2):
                        if any(z[i] != true_sign for i in active):
                            continue
                        nchecks += 1
                        assert depth+1 <= (2*radius-1).bit_length()
                        if z[0] == z[1]:
                            assert z[0] == true_sign
                        elif z == (1,-1):
                            states.append((a+1, right, depth+1))
                        else:
                            states.append((left, a-1, depth+1))
    print('binary-search legal branches:', nchecks)


if __name__ == '__main__':
    test_oracle()
    test_binary_search()
