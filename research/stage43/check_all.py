"""Small exact LP trace, two portfolios on Stage39 real_tree, with Stage36 labels.
Tiny fanouts and slot counts exercise the implementation only.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
from unittest.mock import patch
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage29 import pay
from research.stage39.check_all import geometry, hierarchy
from research.stage29.pay import (circulation_price, feedback, median, menu_gain,
                                  original_certificate, weighted_leaf)
from research.stage36.labels import funded_markets
from research.stage43.check import ETA, STAKE, TAU, SHARE, check, policy


def contracts(menu, extra):
    if not extra:
        return ((Q(1), menu),)
    return ((1-TAU, menu), (TAU, menu+extra))


def real_tree(side, tree=None):
    """Exercise the changed timing on a tiny market with an actual slot cut."""
    chart = pay.ModularMotherChart(((Q(1), Q(side)),), (0,))
    assert not chart.learned
    fans, cut = (1, 3, 3, 3), 2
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
        tree = policy()[0]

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
        # Split once at activation, before any probes of this node.
        accounts = {}
        for key, w in funds.items():
            pivot = key[2]
            if level != cut and pivot is not None and pivot[0]+1 == level:
                accounts[key,False] = w*(1-SHARE)
                accounts[key,True] = w*SHARE
                counts['splits'] += 1
            else:
                accounts[key,False] = w
        assert sum(accounts.values()) == sum(funds.values())
        results = []
        for _ in range(fans[level]):
            crossing = level + 1 == cut
            active, parked, contributions, sent = {}, {}, {}, Counter()
            quotes = Counter()
            for acct, amount in accounts.items():
                key, joint = acct
                h, slots, pivot = key
                distance = 0 if pivot is None else max(0, pivot[0]-level+1)
                phase = 5
                if pivot is not None and pivot[0] >= (cut if level >= cut else 0):
                    phase = min(level-pivot[0]-1, 5)
                if joint:
                    assert phase == 0 and not distance
                    phase = 6
                part = tree.investment(distance) if distance else STAKE[phase]
                if crossing and distance > 0:
                    part *= 1-tree.floor(distance-1)
                parked[acct], contributions[acct] = (1-part)*amount, part*amount
                sent[key] += contributions[acct]
                if distance == 0:
                    offset = level + 1
                    if pivot is not None:
                        j, i, guess = pivot
                        offset = guess-h*path[j][i]+level-j
                    menu = tuple((i, b-offset) for i, b in slots)
                    extra = ((pivot[1], pivot[2]-offset),) if joint else ()
                    split = contracts(menu, extra)
                    active[acct] = (split, ETA[phase])
                    for weight, options in split:
                        quotes[h, options] += parked[acct]*weight*ETA[phase]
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
                gains = [menu_gain(key[0][0], options, price, direction) for _,options in split]
                counts['different_payoffs'] += int(len(set(gains)) > 1)
                change[key] = eta*sum(weight*g for (weight,_),g in zip(split,gains))
            assert sum(parked[key]*g for key, g in change.items()) <= 0
            payout = {a: w*returned[a[0]]/sent[a[0]] for a,w in contributions.items()}
            assert sum(payout.values()) == sum(returned.values())
            updated = {a: w*(1+change.get(a, 0))+payout[a] for a,w in parked.items()}
            assert min(updated.values())>0 and sum(updated.values()) <= sum(accounts.values())
            accounts = updated
            corrected = tuple(p+z for p, z in zip(x, labels, strict=True))
            assert max(demand-side*p for p in corrected) == max(demand-side*p for p in x)-1
            assert max(map(abs, corrected)) <= query_bound
            counts['largest_absolute_proposal'] = max(counts['largest_absolute_proposal'], *map(abs, price))
            counts['largest_absolute_query'] = max(counts['largest_absolute_query'], *map(abs, x))
            counts['largest_absolute_corrected_price'] = max(counts['largest_absolute_corrected_price'],
                                                              *map(abs, corrected))
            counts['actual_quotes'] += 1
            counts['cash_updates'] += len(accounts)
            results.append(corrected)
        refunded = Counter()
        for (key,joint),w in accounts.items():
            refunded[key] += w
        assert sum(refunded.values()) == sum(accounts.values()) <= sum(funds.values())
        for key,w in refunded.items():
            if (key,True) in accounts:
                for joint,weight in [(True,SHARE),(False,1-SHARE)]:
                    mu = accounts[key,joint]/(funds[key]*weight)
                    assert w/funds[key] >= weight*mu
                    counts['entry_bounds'] += 1
        return median(results), refunded

    result, _ = visit(root, ())
    certificate = original_certificate(side, result[0])
    assert certificate == ('feasible' if side == 1 else 'infeasible')
    assert counts['largest_absolute_proposal'] > 0 and counts['slot_cuts'] > 0
    return {'side': side, 'root': result, 'certificate': certificate, **counts}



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
    assert all(m['entry_bounds']==2*m['splits']>0 and m['joint_updates']==3*m['splits'] for m in traces['markets'])
    return dict(seven_option_feedback=cases,changed=changed,traces=traces,
                five_index_rank=geometry(), bundled_reduction=hierarchy())


if __name__ == '__main__':
    result = check()
    here = Path(__file__).parent
    expected = json.loads((here/'rates.json').read_text(encoding='utf-8'))
    assert result == expected
    trace = audit()
    encoded = json.dumps(trace, indent=2,sort_keys=True)+'\n'
    assert json.loads(encoded) == json.loads((here/'trace.json').read_text(encoding='utf-8'))
    print(encoded)
    print({model:x['total'] for model,x in result['general'].items()})
