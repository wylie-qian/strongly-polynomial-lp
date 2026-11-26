"""Exact checks for Stage 7 market directions and progress obstructions.

This finite-explicit-market prototype does not implement the implicit expert
counting oracle or a whole LP solver. Its tests are supplementary evidence;
market_directions.md contains proofs of the structural results. Python stdlib.
"""
from fractions import Fraction as F
from pathlib import Path
import itertools
import json
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'stage6'))
from market_flow import (Expert, active_groups, compatible, max_flow, payoff,
                         utilities, objective)


def all_directions(n):
    return list(itertools.product((-1, 0, 1), repeat=n))


def gain(experts, y, d):
    groups, weights = active_groups(experts, y)
    return sum((w * min(payoff(s, d) for s in group)
                for w, group in zip(weights, groups)), F(0))


def steepest(experts, y):
    values = [(gain(experts, y, d), d) for d in all_directions(len(y))]
    delta = max(a for a, _ in values)
    return delta, [d for a, d in values if a == delta]


def flow_residual_certificate(experts, y):
    """Complete a partial balanced flow and extract a maximum-gain cut direction."""
    groups, weights = active_groups(experts, y)
    h, n, total = len(groups), len(y), sum(weights, F(0))
    source, sink = 2*h, 2*h+1
    capacity = [[F(0) for _ in range(sink+1)] for _ in range(sink+1)]
    links = {}
    for e in range(h):
        capacity[source][e] = weights[e]
        capacity[h+e][sink] = weights[e]
        for f in range(h):
            pair = compatible(groups[e], groups[f], e == f)
            if pair is not None:
                links[e, f] = pair
                capacity[e][h+f] = total
    flow, residual, reachable = max_flow(capacity, source, sink)
    delta = total-flow
    allocation = [{s: F(0) for s in group} for group in groups]
    for (e, f), (s, opposite) in links.items():
        amount = capacity[e][h+f] - residual[e][h+f]
        allocation[e][s] += amount/2
        allocation[f][opposite] += amount/2
    leftover = []
    partial_balance = [F(0)] * n
    for e, part in enumerate(allocation):
        remainder = weights[e] - sum(part.values(), F(0))
        assert remainder >= 0
        leftover.append(remainder)
        for slot, amount in part.items():
            if slot is not None:
                partial_balance[slot[0]] += amount*slot[1]
    assert partial_balance == [0]*n
    assert sum(leftover, F(0)) == delta
    # Any active remainder assignment works. Use deterministic first option.
    for e, part in enumerate(allocation):
        part[groups[e][0]] += leftover[e]
    imbalance = [F(0)]*n
    for e, part in enumerate(allocation):
        assert sum(part.values(), F(0)) == weights[e]
        for slot, amount in part.items():
            if slot is not None:
                imbalance[slot[0]] += amount*slot[1]
    norm = sum(map(abs, imbalance), F(0))
    if delta:
        chosen = {e for e in range(h) if e in reachable}
        neighbors = {f for e, f in links if e in chosen}
        hall = sum((weights[e] for e in chosen), F(0)) - sum(
            (weights[e] for e in neighbors), F(0))
        assert hall == delta
        slots = {s for e in chosen for s in groups[e] if s is not None}
        d = tuple(int((i, 1) in slots)-int((i, -1) in slots) for i in range(n))
    else:
        d = (0,)*n
    actual_gain = gain(experts, y, d)
    brute, _ = steepest(experts, y)
    assert norm == actual_gain == brute == delta
    return {'delta':delta, 'flow':flow, 'mass':total, 'direction':d,
            'gain':actual_gain, 'imbalance':imbalance, 'one_norm':norm}


def layer_decomposition(d):
    levels = sorted({abs(c) for c in d if c})
    previous, layers = F(0), []
    for t in levels:
        v = tuple((1 if c>0 else -1) if abs(c)>=t else 0 for c in d)
        layers.append((t-previous, v))
        previous = t
    return layers


def first_tie(experts, y, d):
    candidates = []
    for e in experts:
        vals = utilities(e, y)
        best = max(vals.values())
        g = min(payoff(s, d) for s, u in vals.items() if u == best)
        for s, u in vals.items():
            r = g-payoff(s, d)
            if u < best and r > 0:
                candidates.append((best-u)/r)
    return min(candidates)


def line_minimum(experts, y, d):
    candidates = {F(0)}
    for e in experts:
        vals = utilities(e, y)
        for a, b in itertools.combinations(vals, 2):
            r = payoff(a, d)-payoff(b, d)
            if r:
                t = (vals[a]-vals[b])/r
                if t > 0:
                    candidates.add(t)
    values = {t:objective(experts, [v+t*c for v, c in zip(y, d)]) for t in candidates}
    best = min(values.values())
    minimizers = [t for t in sorted(candidates) if values[t] == best]
    return minimizers[0], minimizers


def counterexample():
    experts = [Expert(F(3), ((0,-1,1), (1,1,4))),
               Expert(F(3), ((0,-1,0), (1,-1,-1))),
               Expert(F(1), ((0,1,3), (0,-1,0)))]
    y = [F(-1), F(-2)]
    expected = [([F(-1),F(-2)],F(22),F(4),(1,1),F(5,2)),
                ([F(3,2),F(1,2)],F(33,2),F(5),(-1,1),F(1)),
                ([F(1,2),F(3,2)],F(23,2),F(1),(1,1),F(1,2))]
    rows = []
    for ey, ev, edelta, ed, et in expected:
        delta, directions = steepest(experts, y)
        assert (y,objective(experts,y),delta,directions)==(ey,ev,edelta,[ed])
        t, minimizers = line_minimum(experts,y,ed)
        assert minimizers == [et] and t == et
        # Direct side checks complement the exact affine formulas in the note.
        for step in (t/F(2), t+F(1,10), t+1):
            assert objective(experts,[v+step*c for v,c in zip(y,ed)]) > objective(
                experts,[v+t*c for v,c in zip(y,ed)])
        rows.append({'price':y,'objective':objective(experts,y),'delta':delta,
                     'unique_steepest':ed,'unique_ray_minimum_step':t})
        y = [v+t*c for v,c in zip(y,ed)]
    assert y == [F(1),F(2)]
    assert objective(experts,y)==11 and steepest(experts,y)==(F(0),[(0,0)])
    rows.append({'price':y,'objective':F(11),'delta':F(0),'steepest':(0,0)})
    return rows


def run_checks():
    rng = random.Random(2026112607)
    checked, first_steps, bisub_pairs = 0, 0, 0
    for _ in range(100):
        n=rng.randint(1,3)
        experts=[Expert(F(rng.randint(1,5),rng.randint(1,3)),
                 tuple((rng.randrange(n),rng.choice((-1,1)),rng.randint(-3,5))
                       for _ in range(rng.randint(1,4)))) for _ in range(rng.randint(1,8))]
        y=[F(rng.randint(-3,3),2) for _ in range(n)]
        certificate=flow_residual_certificate(experts,y)
        d=[F(rng.randint(-4,4),4) for _ in range(n)]
        layers=layer_decomposition(d)
        assert all(sum((a*v[i] for a,v in layers),F(0))==d[i] for i in range(n))
        assert gain(experts,y,d)==sum((a*gain(experts,y,v) for a,v in layers),F(0))
        assert gain(experts,y,d)<=certificate['delta']
        for _ in range(10):
            u,v=[rng.choice(all_directions(n)) for _ in range(2)]
            meet=tuple(a if a==b else 0 for a,b in zip(u,v))
            join=tuple(a if a==b else b if a==0 else a if b==0 else 0 for a,b in zip(u,v))
            # -gain, not gain, is bisubmodular.
            assert gain(experts,y,u)+gain(experts,y,v)<=gain(experts,y,meet)+gain(experts,y,join)
            bisub_pairs+=1
        if certificate['delta']:
            direction=certificate['direction']
            t=first_tie(experts,y,direction)
            yn=[a+t*b for a,b in zip(y,direction)]
            assert objective(experts,yn)==objective(experts,y)-t*certificate['delta']
            assert steepest(experts,yn)[0]<=certificate['delta']
            first_steps+=1
        # B is only an upper bound on bids; negative bids need no absolute value.
        B=max([F(0)]+[F(b) for e in experts for i,s,b in e.options])
        clipped=[max(-B,min(B,c)) for c in y]
        assert all(max(utilities(e,clipped).values())<=max(utilities(e,y).values()) for e in experts)
        checked+=1
    # First-tie directions repeat even in one dimension.
    hinges=[Expert(F(1),((0,1,1),)),Expert(F(1),((0,1,2),))]
    assert steepest(hinges,[F(0)])==(F(2),[(1,)])
    assert steepest(hinges,[F(1)])==(F(1),[(1,)])
    report={'arithmetic':'fractions.Fraction throughout','explicit_random_markets':checked,
        'flow_deficit_equals_min_residual_equals_ternary_steepness':True,
        'signed_coarea_checks':checked,'bisubmodular_pair_checks':bisub_pairs,
        'first_affine_step_nonincrease_checks':first_steps,'clipping_checks':checked,
        'full_ray_counterexample':counterexample(),
        'first_tie_direction_repetition_verified':True,
        'not_proved_by_tests':['implicit aggregation algorithm','global strong polynomial step bound',
                              'whole LP correctness','formal max-flow/min-cut']}
    path=Path(__file__).with_name('market_directions_checks.json')
    path.write_text(json.dumps(report,default=lambda a:str(a) if isinstance(a,F) else a,indent=2)+'\n')
    print(json.dumps(report,default=str,indent=2))

if __name__=='__main__':
    run_checks()
