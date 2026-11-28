"""Compare four-identifier rank lookups to raw seven-edge sums, including clamping."""

from collections import Counter
from itertools import product
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage28.threshold_audit import cold_root


def sign(x):
    return (x > 0) - (x < 0)


def check_sheets(unary, shift, internal, radius, seed, internal_events=None):
    """Two local events, one shared pivot descriptor, six ordered physical slots."""
    rng = Random(seed)
    n = len(unary[0])
    goods, events = range(n), range(len(unary))
    internal_events = events if internal_events is None else internal_events
    pivots = (-1, *goods)  # -1 denotes the zero-pivot group
    branches = ('raw', 'lower', 'upper')
    report = Counter()

    def parts(item, pivot, event, sense, branch):
        if branch == 'raw':
            return sense * unary[event][item], -sense * (0 if pivot == -1 else shift[event][pivot])
        return (-radius if branch == 'lower' else radius), 0

    # Clamping and strict offsets may depend on both IDs. Only the short
    # branch tag is passed between the two independent sheets at query time.
    endpoints = {}
    for item, pivot, event, sense in product(goods, pivots, events, (-1, 1)):
        raw = sense * (unary[event][item] - (0 if pivot == -1 else shift[event][pivot]))
        branch = 'lower' if raw < -radius else 'upper' if raw > radius else 'raw'
        endpoints[item, pivot, event, sense] = max(-radius, min(radius, raw)), branch
        assert sum(parts(item, pivot, event, sense, branch)) == endpoints[item, pivot, event, sense][0]

    left, right = {}, {}
    left_recipes = list(product(events, internal_events, internal_events, internal_events))
    right_recipes = list(product(internal_events, internal_events, events, events))
    for a, b, c, d in product(goods, repeat=4):
        for (u, e, f, g), branch in product(left_recipes, branches):
            item = parts(a, -1, u, 1, branch)[0]
            left[(a, b, c, d), (u, e, f, g), branch] = (
                item + internal[e][a][b] + internal[f][b][c] + internal[g][c][d])
    for d, e, f, j in product(goods, goods, goods, pivots):
        for (p, q, v, u), lv, rv in product(right_recipes, branches, branches):
            # Both exit events carry their own pivot offset. The receiving
            # sheet never reads the left exit's commodity.
            last_item, last_shift = parts(f, j, v, -1, rv)
            first_shift = parts(0, j, u, 1, lv)[1]
            right[(d, e, f, j), (p, q, v, u), lv, rv] = (
                internal[p][d][e] + internal[q][e][f] + last_item + last_shift + first_shift)
    ordered = sorted({0, *left.values(), *(-x for x in right.values())})
    rank = {value: i for i, value in enumerate(ordered)}
    left_rank = {key: rank[value] for key, value in left.items()}
    right_neg_rank = {key: rank[-value] for key, value in right.items()}
    report.update(left_sheet=len(left), right_sheet=len(right), distinct_wide_sums=len(ordered))
    report['max_bits'] = max(abs(value).bit_length() for value in ordered)

    for t in range(7000):
        a, b, c, d, e, f = (rng.randrange(n) for _ in range(6))
        j = rng.choice(pivots)
        choices = (events, *([internal_events]*5), events)
        u, s, h, g, p, q, v = (rng.choice(pool) for pool in choices)
        if t % 7 == 0:
            u = s = h = g = p = q = v = 0
            f, j = a, -1
        if t % 5 == 0:
            j, v, u = a, 1, 0
        if n >= 7 and t % 3 == 0:
            a, b, c, d, e, f, j = rng.sample(goods, 7)
        first, lb = endpoints[a, j, u, 1]
        last, rb = endpoints[f, j, v, -1]
        exact = (first + internal[s][a][b] + internal[h][b][c] + internal[g][c][d]
                 + internal[p][d][e] + internal[q][e][f] + last)
        i = left_rank[(a, b, c, d), (u, s, h, g), lb]
        k = right_neg_rank[(d, e, f, j), (p, q, v, u), lb, rb]
        assert sign(i-k) == sign(exact)
        report[('negative', 'zero', 'positive')[sign(exact)+1]] += 1
        report['clipped'] += lb != 'raw' or rb != 'raw'
        report['repeated_good'] += len({a, b, c, d, e, f}) < 6
        report['seven_distinct_ids'] += j != -1 and len({a,b,c,d,e,f,j}) == 7
        if j != -1 and u != v and shift[u][j] != shift[v][j] and lb == rb == 'raw':
            report['different_pivot_shifts'] += 1
    return dict(report)


def checks():
    wide = 1 << 4096
    potentials = (0, wide-5, -wide+2)
    unary = (potentials, tuple(x+5-i for i, x in enumerate(potentials)))
    shifts = ((wide//2, -wide, 2), (-wide//2, wide+3, -1))
    inner = tuple(tuple(tuple(y-x + (event*(i+2*j-3)) for j,y in enumerate(potentials))
                        for i,x in enumerate(potentials)) for event in range(2))
    stress = check_sheets(unary, shifts, inner, wide+3, 2905)
    assert stress['max_bits'] > 4096 and stress['clipped'] and stress['different_pivot_shifts']
    assert min(stress[k] for k in ('negative', 'zero', 'positive')) > 0

    # Reuse the actual first and last quotes of a certified small empty-history
    # market. This checks the six-slot comparator on repeated real commodity
    # prices; it is independent of the new funded-tree end-to-end fixture.
    actual = cold_root(-1, 7)
    prices = tuple(tuple(map(int, row)) for row in (actual['prices'][0], actual['prices'][-1]))
    assert prices[0] != prices[1]
    inner = tuple(tuple(tuple(row[j]-row[i] for j in range(2)) for i in range(2))
                  for row in prices)
    market = check_sheets(prices, prices, inner, 2, 2906)
    assert market['different_pivot_shifts'] and market['zero']
    levels = (0, 51, -100, 311, 177, -150, 70)
    prices7 = (levels, tuple(x+i-3 for i,x in enumerate(levels)))
    shifts7 = (tuple(x//2+3 for x in levels), tuple(2*x+7 for x in levels))
    interior = (tuple(tuple(y-x for y in levels) for x in levels),)
    distinct = check_sheets(prices7, shifts7, interior, 240, 2907, internal_events=(0,))
    assert distinct['seven_distinct_ids'] > 2000 and distinct['repeated_good'] > 0
    return {'wide_integer_fixture': stress, 'real_history_comparisons': market,
            'seven_commodity_fixture': distinct,
            'empty_history_source_quotes': prices, 'source_root': actual['root']}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
