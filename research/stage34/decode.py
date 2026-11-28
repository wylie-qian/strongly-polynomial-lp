"""Check prefix recovery, price inversions, envelope closure and weighted charges exactly."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
from random import Random
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage32 import recovery as lp
from research.stage33.paths import inspect_market
from research.stage28.cash import original_certificate as scalar_certificate


def prefixes(price):
    result = [frozenset()]
    for level in sorted(set(price), reverse=True):
        result.append(result[-1] | {i for i, v in enumerate(price) if v == level})
    return result


def greedy_basis(rows, price):
    order = sorted(range(len(price)), key=lambda i: (-price[i], i))
    columns = [tuple(row[i] for row in rows) for i in order]
    return tuple(order[j] for j in lp.independent_rows(columns))


def candidates(rows, price, radius):
    cuts = prefixes(price)
    # Test inexpensive high priority candidates before opening the edit balls.
    yield greedy_basis(rows, price)
    yield from cuts
    for edits in range(1, radius + 1):
        for changed in combinations(range(len(price)), edits):
            for cut in cuts:
                yield cut.symmetric_difference(changed)


def decode(rows, rhs, price, radius=3):
    for count, subset in enumerate(candidates(rows, price, radius), 1):
        vector = lp.support_solution(rows, rhs, len(price), sorted(subset))
        if vector is not None:
            return vector, count
    return None, count


def matching_size(price, target):
    # Each positive slot prefers the smallest eligible negative price.
    available = sorted(price[i] for i in range(len(price)) if i not in target)
    matches = 0
    for value in sorted(price[i] for i in target):
        at = next((k for k, other in enumerate(available) if value <= other), None)
        if at is not None:
            available.pop(at)
            matches += 1
    return matches


def check_order():
    checks = ties = 0
    for n in range(1, 6):
        for price in product((-1, 0, 1), repeat=n):
            cuts = prefixes(price)
            for mask in range(1 << n):
                target = {i for i in range(n) if mask & (1 << i)}
                edits = min(len(target.symmetric_difference(cut)) for cut in cuts)
                assert edits == matching_size(price, target)
                wrong = {i for i, p in enumerate(price) if
                         (p <= 0 if i in target else p >= 0)}
                assert edits <= len(wrong)
                checks += 1
                ties += bool(len(set(price)) != n and edits)
    return {'orders_and_targets': checks, 'tied_instances_requiring_edits': ties}


def check_original():
    cases = [(((1,), (-1,)), (3, -1), (1,), 'finite'),
             (((-1,),), (0,), (1,), 'unbounded'),
             (((1,), (-1,)), (0, -1), (1,), 'infeasible')]
    result = {}
    for matrix, rhs, cost, expected in cases:
        certificates = []
        solved = []
        for system in lp.alternatives(matrix, rhs, cost):
            rows, bounds, size = lp.pair_data(system)
            true = set(lp.reference_support(system, Counter()))
            # Prescribed translated prices: the strict positive mask contains every slot.
            price = tuple(11 if i in true else 4 for i in range(2 * size))
            vector, attempts = decode(rows, bounds, price)
            assert vector is not None
            certificates.append(lp.original_certificate(system, vector))
            solved.append(attempts)
        (f, _), (u, direction), (s, pair) = certificates
        actual = 'infeasible' if f < 0 else 'unbounded' if u > 0 else 'finite'
        assert actual == expected
        if actual == 'unbounded':
            assert lp.dot(cost, direction) > 0 and all(lp.dot(row, direction) <= 0 for row in matrix)
        if actual == 'finite':
            assert s == 1
            n, m = len(cost), len(rhs)
            scale = pair[-1]
            x, y = tuple(a/scale for a in pair[:n]), tuple(a/scale for a in pair[n:n+m])
            slacks = tuple(b-lp.dot(row, x) for row,b in zip(matrix, rhs, strict=True))
            assert scale >= 1 and min((*y, *slacks)) >= 0
            assert lp.dot(rhs, y) == lp.dot(cost, x)
            assert all(lp.dot([row[j] for row in matrix], y) == c for j,c in enumerate(cost))
            assert all(a+b>0 for a,b in zip(slacks, y, strict=True))
        result[expected] = solved
    # High-valued parallel nuisance columns make all three-edit threshold repairs fail.
    rows = tuple(tuple((j+1)*int(i == 5) for j in range(7))
                 + tuple(int(i == j) for j in range(5)) for i in range(6))
    rhs, price = (1, 1, 1, 1, 1, 0), (9,)*7+(1,)*5
    vector, attempts = decode(rows, rhs, price)
    assert attempts == 1 and vector == (0,)*7+(1,)*5
    assert all(lp.support_solution(rows, rhs, 12, sorted(c)) is None
               for c in list(candidates(rows, price, 3))[1:])
    result['greedy_recovers_before_any_three_edit_cut'] = True
    return result


def compatible(h, demand, history):
    for price, labels in history:
        residual = {i: a-h*price[i] for i, a in demand.items()}
        high = max(residual.values())
        if any(labels[i] != h and high <= d+2 for i,d in residual.items()):
            return False
    return True


def check_envelopes():
    rng = Random(34)
    checks = mixed_supports = 0
    for _ in range(180):
        n = 4
        history = [(tuple(rng.randrange(-4,5) for _ in range(n)),
                    tuple(rng.choice((-1,0,1)) for _ in range(n))) for _ in range(2)]
        for h in (-1,1):
            admissible = []
            for a in product(range(4),repeat=n):
                demand = {i:v for i,v in enumerate(a) if v}
                if demand and compatible(h,demand,history):
                    admissible.append(demand)
            if not admissible:
                continue
            envelope = {i:max(d.get(i,0) for d in admissible) for i in range(n)}
            envelope = {i:v for i,v in envelope.items() if v}
            assert compatible(h,envelope,history)
            mixed_supports += len({tuple(d) for d in admissible}) > 1
            checks += 1
    assert mixed_supports > 10
    return {'nonempty_families':checks,'different_supports':mixed_supports}


def check_fractional():
    prices = ((0,0,3,3),(0,3,0,3),(3,0,0,3))
    small = ({0:1},{1:1},{2:1})
    weights = (Q(1,2),)*3
    counts = [0]*3
    for p in prices:
        failed = [any(p[i]<a for i,a in d.items()) for d in small]
        assert sum(w*f for w,f in zip(weights,failed,strict=True)) == 1
        counts = [c+f for c,f in zip(counts,failed,strict=True)]
    assert len(prices) == sum(w*c for w,c in zip(weights,counts,strict=True))
    return {'rejection_incidence_rows':len(prices),'weight':str(sum(weights)),
            'per_witness_counts':counts,'unused_target':3}


def check_organic():
    worlds = {}
    for side in (-1,1):
        market, root = inspect_market(50,side,100,(5,1,1,1,1),stop=True)
        rhs = side * 2**50
        # This tiny interface only requests side of target 0; check both candidate masks on raw data.
        cert = next(value for cut in prefixes(root)
                    if (value := scalar_certificate(rhs,1 if 0 in cut else -1)) is not None)
        assert cert == ('feasible' if side > 0 else 'infeasible')
        worlds[side] = {'root':root,'quotes':market.counts['quotes'],'original_result':cert}
    assert worlds[-1]['root'] == worlds[1]['root']
    return worlds


if __name__ == '__main__':
    print(json.dumps({'order':check_order(),'original_auxiliaries':check_original(),
                      'envelopes':check_envelopes(),'fractional':check_fractional(),
                      'actual_cold_roots':check_organic()},sort_keys=True))
