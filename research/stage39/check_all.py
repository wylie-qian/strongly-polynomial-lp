"""Small exact LP trace, adapted from Stage29 pay.real_tree, with Stage36 labels.
Tiny fanouts and slot counts exercise the implementation only.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from unittest.mock import patch
from random import Random
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage29 import pay
from research.stage29.pay import (circulation_price, feedback, median, menu_gain,
                                  original_certificate, weighted_leaf)
from research.stage32.transfer import phase_parameters
from research.stage36.labels import funded_markets
from research.stage39.check import ETA, STAKE, TAU, check


def contracts(menu, extra):
    if not extra:
        return ((Q(1), menu),)
    return ((1-TAU, menu), (TAU, menu+extra))


def real_tree(side, tree=None):
    """Exercise the changed timing on a tiny market with an actual slot cut."""
    chart = pay.ModularMotherChart(((Q(1), Q(side)),), (0,))
    assert not chart.learned
    fans, cut = (3, 1, 3, 1), 2
    radius, depth = 2, len(fans)
    proposal_bound = depth * (2*radius+depth+1)
    query_bound = proposal_bound + depth
    delta, boost = Q(1, 10), Q(4)
    normalizer = 1 + (boost-1)*delta
    assert (2/normalizer)**len(fans) > 4
    # The two true circuit magnitudes are equal. Use common demand two.
    demand, guesses = 2, (-radius, radius)
    estimates = tuple(product(range(2), guesses))
    pivots = (None, *product(range(len(fans)), range(2), guesses))
    root = dict.fromkeys(product((-1, 1), product(estimates, repeat=2), pivots), Q(1))
    counts = Counter()
    if tree is None:
        tree = phase_parameters(6)[0]

    def legal_leaf(path):
        masses, thresholds = (Q(1, 2), Q(1, 2)), {0}
        for proposal in path:
            d = tuple(demand-side*y for y in proposal)
            order = sorted(range(2), key=lambda i: (-d[i], i))
            raised = [Q(0), Q(0)]
            for i in order:
                raised[i] = min(masses[i], delta-sum(raised))
            new_thresholds = set()
            for t in thresholds:
                light = sum(masses[i] for i in range(2) if d[i] > t) <= delta
                children = {t+1} if light else {d[i] for i in range(2) if raised[i] > 0}
                assert all(u > t and all(raised[i] == masses[i]
                                         for i in range(2) if d[i] > u) for u in children)
                new_thresholds.update(children)
            thresholds = new_thresholds
            masses = tuple((masses[i]+(boost-1)*raised[i])/normalizer for i in range(2))
        result = weighted_leaf(path, (boost,)*len(path))
        assert all(max(demand-side*x for x in result) <= t for t in thresholds)
        counts['legal_leaf_thresholds'] += len(thresholds)
        return result

    def visit(funds, path):
        level = len(path)
        if level == len(fans):
            return legal_leaf(path), funds
        results = []
        for _ in range(fans[level]):
            crossing = level + 1 == cut
            active, parked, sent = {}, {}, {}
            quotes = Counter()
            for key, amount in funds.items():
                h, slots, pivot = key
                distance = 0 if pivot is None else max(0, pivot[0]-level+1)
                phase = -1
                if pivot is not None and pivot[0] >= (cut if level >= cut else 0):
                    phase = min(level-pivot[0]-1, len(ETA)-1)
                part = tree.investment(distance) if distance else STAKE[phase]
                if crossing and distance > 0:
                    part *= 1-tree.floor(distance-1)
                parked[key], sent[key] = (1-part)*amount, part*amount
                if distance == 0:
                    offset = level + 1
                    if pivot is not None:
                        j, i, guess = pivot
                        offset = guess-h*path[j][i]+level-j
                    menu = tuple((i, b-offset) for i, b in slots)
                    extra = ((pivot[1], pivot[2]-offset),) if phase == 0 else ()
                    split = contracts(menu, extra)
                    active[key] = (split, ETA[phase])
                    for weight, options in split:
                        quotes[h, options] += parked[key]*weight*ETA[phase]
                    counts['joint_updates'] += int(bool(extra))
            price, _ = circulation_price([(h, w, menu) for (h, menu), w in quotes.items()], 2)
            bound = max(abs(b) for _, menu in quotes for _, b in menu)
            price = tuple(max(-bound, min(bound, p)) for p in price)
            assert max(map(abs, price)) <= (level+1)*(2*radius+depth+1)
            next_path = (*path, price)
            if crossing:
                projection = {(h, slots, pivot): (h, slots[:1], pivot) for h, slots, pivot in sent}
                child_groups = {(h, slots, pivot): (h, slots[0][0], None if pivot is None else pivot[:2])
                                for h, slots, pivot in dict.fromkeys(projection.values())}
                parent_groups = {key: child_groups[p] for key, p in projection.items()}
                # All live bid guesses within one physical group share its prior.
                number = Counter(child_groups.values())
                pooled = Counter()
                for key, amount in sent.items():
                    pooled[parent_groups[key]] += amount
                child_funds = {key: pooled[group] / number[group] for key, group in child_groups.items()}
                x, refunded = visit(child_funds, next_path)
                child_returns = Counter()
                for key, amount in refunded.items():
                    child_returns[child_groups[key]] += amount
                returned = {key: sent[key] * child_returns[group] / pooled[group]
                            for key, group in parent_groups.items()}
                assert sum(returned.values()) == sum(refunded.values())
                counts['slot_cuts'] += 1
            else:
                x, returned = visit(sent, next_path)
            assert sum(returned.values()) <= sum(sent.values())
            assert max(map(abs, x)) <= query_bound
            labels, _ = pay.soft_labels(chart, x)
            direction = feedback(price, x, labels)
            change = {}
            for key, (split, eta) in active.items():
                gains = [menu_gain(key[0], options, price, direction) for _,options in split]
                counts['different_payoffs'] += int(len(set(gains)) > 1)
                change[key] = eta*sum(weight*g for (weight,_),g in zip(split,gains))
            assert sum(parked[key]*g for key, g in change.items()) <= 0
            updated = {key: w*(1+change.get(key, 0)) + returned[key]
                       for key, w in parked.items()}
            assert all(w > 0 for w in updated.values()) and sum(updated.values()) <= sum(funds.values())
            funds = updated
            corrected = tuple(p+z for p, z in zip(x, labels, strict=True))
            assert max(demand-side*p for p in corrected) == max(demand-side*p for p in x)-1
            assert max(map(abs, corrected)) <= query_bound
            counts['largest_absolute_proposal'] = max(counts['largest_absolute_proposal'], *map(abs, price))
            counts['largest_absolute_query'] = max(counts['largest_absolute_query'], *map(abs, x))
            counts['largest_absolute_corrected_price'] = max(counts['largest_absolute_corrected_price'],
                                                              *map(abs, corrected))
            counts['actual_quotes'] += 1
            counts['cash_updates'] += len(funds)
            results.append(corrected)
        return median(results), funds

    result, _ = visit(root, ())
    certificate = original_certificate(side, result[0])
    assert certificate == ('feasible' if side == 1 else 'infeasible')
    assert counts['largest_absolute_proposal'] > 0 and counts['slot_cuts'] > 0
    return {'side': side, 'root': result, 'certificate': certificate, **counts}



def geometry():
    from research.stage31.market import check_rank, add_forms
    rng = Random(3900)
    # Pair-dependent endpoints, with two distinct events and exact cancellation.
    n = 3
    atoms = [(1 << 310)*rng.randrange(-4,5)+rng.randrange(-8,9) for _ in range(3*n*n)]
    def edge(i,j,kind):
        return kind*n*n+i*n+j
    left, right = {}, {}
    for i,j,k,b in product(range(n), repeat=4):
        left[i,j,k,b] = tuple((e,1) for e in (edge(b,i,0),edge(i,j,1),edge(j,k,1)))
        for l in range(n):
            right[i,j,k,l,b] = tuple((e,-1) for e in
                (edge(i,j,1),edge(j,k,1),edge(k,l,1),edge(l,b,2)))
    keys = list(left.values())+list(right.values())
    # Deliberate 7-edge zero, using a pair-specific closing coefficient.
    atoms[edge(0,0,2)] = -atoms[edge(0,0,0)]-5*atoms[edge(0,0,1)]
    # Each atom appears once in a sparse form, even when slots coincide.
    packed = [add_forms(*((term,) for term in row)) for row in keys]
    for raw,form in zip(keys,packed):
        assert sum(atoms[i]*c for i,c in raw)==sum(atoms[i]*c for i,c in form)
    return check_rank(atoms,packed,64)


def hierarchy():
    # Small bundled edge groups. The Stage28 heuristic scores in floating point,
    # then checks both spectral inequalities exactly with rational Schur pivots.
    from research.stage28.star import grouped_selection
    rng = Random(3902)
    groups = [((rng.randrange(3), 3+rng.randrange(2)),(5,6+rng.randrange(3)))
              for _ in range(1440)]
    batches = [[(g,Q(1)) for g in groups[j:j+360]] for j in range(0,1440,360)]
    sizes = []
    while batches:
        out = []
        for batch in batches:
            scales = {}
            for g,w in batch:
                a = w.numerator.bit_length()-w.denominator.bit_length()
                unit = Q(2)**a
                if unit>w:
                    unit /= 2
                scales.setdefault(unit,[]).append((g,w/unit))
            merged = []
            for unit,items in scales.items():
                edges,weights=zip(*items)
                assert all(1<=w<2 for w in weights)
                chosen,_,_ = grouped_selection(edges,weights,9,13,Q(2,5))
                merged.extend((g,unit*w) for g,w in zip(edges,chosen) if w>0)
            out.append(merged)
        sizes.append(sum(map(len,out)))
        if len(out)==1:
            break
        batches=[x+y for x,y in zip(out[::2],out[1::2])]
    assert sizes[-1]<len(groups)
    return dict(inputs=len(groups),retained_by_level=sizes)


def audit():
    # All signs and all feedback vectors, including ties, on 6+1 actual options.
    cases = changed = 0
    for h, old_price, shift in product((-1,1),(-2,0,3),(-1,0,1)):
        b = 2
        off = b-h*old_price+1
        menu = tuple((i, (i+shift)%3-off) for i in range(6))
        split = contracts(menu, ((6,b-off),))
        assert split[1][1][-1][1] == h*old_price-1
        for direction in product((-1,1), repeat=7):
            price = (0,)*7
            gains = [menu_gain(h,opts,price,direction) for _,opts in split]
            assert -1 <= sum(w*g for (w,_),g in zip(split,gains)) <= 1
            changed += gains[0] != gains[1]
            cases += 1
    assert changed
    with patch.object(pay,'real_tree',real_tree):
        traces = funded_markets()
    assert all(m['joint_updates']>0 and m['different_payoffs']>0 for m in traces['markets'])
    return dict(seven_option_feedback=cases,changed=changed,traces=traces,
                five_index_rank=geometry(), bundled_reduction=hierarchy())


if __name__ == '__main__':
    result = check()
    here = Path(__file__).parent
    expected = json.loads((here/'rates.json').read_text(encoding='utf-8'))
    assert result == expected
    trace = audit()
    encoded = json.dumps(trace, indent=2,sort_keys=True)+'\n'
    (here/'trace.json').write_bytes(encoded.encode())
    print(encoded)
    print({model:x['total'] for model,x in result['general'].items()})
