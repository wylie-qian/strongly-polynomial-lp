"""Exact cold-start multi-type LP histories; never use a synthetic label oracle.

The declared candidate radius in these finite experiments is independent of
an asymptotic bound for the published general compressor. All logs of the
actual positive circuits in this disjoint-ray family are explicitly covered.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
import argparse
import hashlib
import json
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / 'research/stage17'), str(ROOT / 'research/stage16')]
from real_trace import ColdCalibration, add_spreads, balanced_price, label_lp, pow2
from check_trajectory import TwoTypeMarket, compress_history
from three_type_market import ThreeTypeMarket
from symbolic_pool import SymbolicPool


def exact_quote(n, radius, history, target=0):
    """Exact L-natural local optimality, checked at every dyadic scale.

    At grid distance d, all simultaneous +d and -d moves on arbitrary
    coordinate subsets are tested. The final d=1 local criterion certifies
    a global minimizer of this L-natural convex market. Lexicographic ties
    select the least integer minimizer. This is a verification implementation,
    not the claimed N^23 general algorithm.
    """
    groups, _ = compress_history(n, target, history)
    plus = SymbolicPool(radius, 1, target, n, history)
    minus = SymbolicPool(radius, -1, target, n, history)
    assert plus.count and minus.count
    bound = radius - 1

    def expand(point):
        full = [0] * n
        for value, group in zip(point, groups):
            for i in group:
                full[i] = value
        return tuple(full)

    @lru_cache(maxsize=None)
    def value(point):
        p = expand(point)
        return minus.count * plus.evaluate(p)[1] + plus.count * minus.evaluate(p)[1]

    masks = [mask for mask in product((0,1), repeat=len(groups)) if any(mask)]
    p = (0,) * len(groups)
    scale = 1 << bound.bit_length()
    checks = 0
    while scale:
        while True:
            old = (value(p), p)
            best = old
            for sign in (-1, 1):
                for mask in masks:
                    q = tuple(x + sign*scale*m for x,m in zip(p,mask))
                    if all(-bound <= x <= bound for x in q):
                        checks += 1
                        best = min(best, (value(q), q))
            if best == old:
                break
            p = best[1]
        scale //= 2
    return expand(p), {'objective_evaluations': value.cache_info().misses,
                       'neighborhood_checks': checks,
                       'plus_cells': len(plus.cells), 'minus_cells': len(minus.cells)}


def ray_instance(lengths, spare=True):
    r = len(lengths)
    n = 2*r + int(spare)
    positive, negative = [], []
    for i,L in enumerate(lengths):
        p, m = [F(0)]*n, [F(0)]*n
        p[i], p[r+i] = 1, pow2(-L)
        m[i], m[r+i] = -pow2(-L), 1
        positive.append(p)
        negative.append(m)
    if spare:
        negative.append([F(j == n-1) for j in range(n)])
    return positive, negative


def verify_true_circuits(radius, lengths, records):
    """All extreme nonnegative rays of this direct sum, not sampled witnesses.

    In the positive space each independent coefficient must be >= 0 because
    its leading coordinate equals that coefficient.  In the orthogonal space
    each mixed pair forces its coefficient to zero, leaving the spare axis.
    """
    r = len(lengths)
    checks = 0
    for row in records:
        price, labels = row['price'], row['labels']
        for i,L in enumerate(lengths):
            assert 0 <= L <= radius-1
            scores = {i:-price[i],r+i:-L-price[r+i]}
            peak = max(scores.values())
            assert all(labels[j] == 1 for j,v in scores.items() if v == peak)
            checks += 1
        assert labels[-1] == -1
        checks += 1
    return {'all_nonnegative_circuits_enumerated':True,
            'positive_supports':[[i,r+i] for i in range(r)],
            'positive_normalized_demands':[[0,-L] for L in lengths],
            'negative_supports':[[2*r]],
            'negative_normalized_demands':[[0]],
            'checked_circuit_replies':checks,
            'target_zero_true_candidate_survives_every_reply':True,
            'max_true_demand_span':max(lengths)}


def trace(radius, lengths, limit=20, verbose=False):
    positive,negative = ray_instance(lengths)
    n, rank = len(positive[0]), len(positive)
    assert max(lengths) < radius
    cal = ColdCalibration(positive, negative, n)
    history, records = [], []
    for step in range(limit):
        pools = [SymbolicPool(radius,s,0,n,history) for s in (1,-1)]
        before = [p.count for p in pools]
        if not all(before):
            break
        groups,_ = compress_history(n,0,history)
        timer = time.monotonic()
        info = {}
        if not history:
            price = (0,)*n
        elif len(groups) <= 2:
            price = TwoTypeMarket(n,radius,0,history).quote()
        elif len(groups) <= 3:
            price = ThreeTypeMarket(n,radius,0,history).quote()
        else:
            price,info = exact_quote(n,radius,history)
        output,pivots = cal.ask(price)
        labels = label_lp(output,n,rank)
        history.append((price,labels))
        after = [SymbolicPool(radius,s,0,n,history).count for s in (1,-1)]
        ratio = F(after[0]*after[1], before[0]*before[1])
        assert ratio <= F(1,4), (price,labels,ratio)
        item = {'round':step+1,'price':price,'labels':labels,'pivots':pivots,
                'history_types_before':len(groups),
                'history_types_after':len(compress_history(n,0,history)[0]),
                'candidate_counts_before':before,'candidate_counts_after':after,
                'pair_retention':str(ratio), 'seconds':round(time.monotonic()-timer,4),
                **info}
        records.append(item)
        if verbose:
            print(json.dumps(item),flush=True)
    edges={}
    add_spreads(edges,cal.last_proxies)
    spread,price = balanced_price(edges,n)
    normalized = tuple(int(p-price[0]) for p in price)
    answer,_ = cal.ask(normalized)
    return {'dimension':n,'rank':rank,'declared_radius':radius,'lengths':lengths,
            'cutoff':cal.cutoff,'restarts':cal.restarts,'rounds':records,
            'true_circuit_audit':verify_true_circuits(radius,lengths,records),
            'declared_radius_scope':'The actual same-side circuit log ranges are covered; this is not the published compressor uniform radius.',
            'original_space_witness_available_from_start':True,
            'balanced_price':normalized,'balanced_spread':str(spread),
            'balanced_labels':label_lp(answer,n,rank)}


def stationary_four_type_probe():
    """A real four-type prefix; spread minimization alone repeats forever.

    This deliberately does not apply the original-matrix certificate exit:
    the ray rows already certify the answer. It refutes an unconditional
    candidate-contraction lemma, not every certificate-aware solver.
    """
    radius, lengths, n = 64, [8,20], 5
    prefix = [((0,0,0,0,0),(1,1,-1,-1,-1)),
              ((0,11,-19,-19,-19),(-1,-1,1,1,-1)),
              ((0,7,-6,-6,-27),(1,1,1,-1,-1))]
    positive,negative = ray_instance(lengths)
    cal = ColdCalibration(positive,negative,n)
    edges = {}
    for p,z in prefix:
        output,_ = cal.ask(p)
        assert label_lp(output,n,2) == z
        add_spreads(edges,cal.last_proxies)
    history = list(prefix)
    assert len(compress_history(n,0,history)[0]) == 4
    steps = []
    for k in range(2):
        before = [SymbolicPool(radius,s,0,n,history).count for s in (1,-1)]
        spread, raw = balanced_price(edges,n)
        price = tuple(int(x-raw[0]) for x in raw)
        assert spread == 0 and price == (0,12,-8,-8,-8)
        output,_ = cal.ask(price)
        labels = label_lp(output,n,2)
        assert labels == (1,1,1,1,-1)
        prior_edges = dict(edges)
        add_spreads(edges,cal.last_proxies)
        assert edges == prior_edges
        history.append((price,labels))
        after = [SymbolicPool(radius,s,0,n,history).count for s in (1,-1)]
        assert all(before) and all(after)
        retention = F(after[0]*after[1],before[0]*before[1])
        proxy_rows = [(side, sorted(logs.items())) for side,logs in cal.last_proxies]
        edge_rows = sorted((i,j,str(v)) for (i,j),v in edges.items())
        steps.append({'price':price,'labels':labels,'spread':str(spread),
                      'proxy_rows':proxy_rows,
                      'proxy_rows_sha256':hashlib.sha256(json.dumps(proxy_rows).encode()).hexdigest(),
                      'edge_cache_sha256':hashlib.sha256(json.dumps(edge_rows).encode()).hexdigest(),
                      'candidate_counts_before':before,
                      'candidate_counts_after':after,
                      'pair_retention':str(retention),
                      'all_cached_edge_weights_unchanged':True})
    assert steps[-1]['pair_retention'] == '1'
    assert steps[0]['proxy_rows_sha256'] == steps[1]['proxy_rows_sha256']
    assert steps[0]['edge_cache_sha256'] == steps[1]['edge_cache_sha256']
    return {'prefix':prefix,'radius':radius,'lengths':lengths,
            'nonanchor_history_types':4,'probes':steps,
            'scope':'No further shrinkage under repeated pure spread pricing; original ray certificates are already available and a certificate-aware algorithm should exit.'}


def higher_type_probe(recompute_price=False):
    """Three real canonical replies can yield five or six non-anchor types."""
    from four_type_market import FixedTypeMarket
    radius, n = 64, 7
    prefix = [((0,)*n,(1,1,1,-1,-1,-1,-1)),
              ((0,9,9,-14,-14,-14,-14),(-1,-1,1,1,1,-1,-1))]
    assert TwoTypeMarket(n,radius,0,prefix[:1]).quote() == prefix[1][0]
    market = FixedTypeMarket(n,radius,0,prefix)
    price = (0,4,22,-3,-3,-21,-21)
    if recompute_price:
        assert market.quote() == price
    point = tuple(price[g[0]] for g in market.groups)
    def objective(q):
        return sum(market.pools[-s].count * pool.value((0,*(s*x for x in q)))
                   for s,pool in market.pools.items())
    optimum = (objective(point),point)
    local_checks=0
    for sign in (-1,1):
        for mask in product((0,1),repeat=len(point)):
            if not any(mask):
                continue
            q=tuple(x+sign*m for x,m in zip(point,mask))
            if all(abs(x) < radius for x in q):
                assert (objective(q),q) >= optimum
                local_checks += 1
    cases=[]
    for lengths in ([8,12,40],[8,8,32],[8,16,40]):
        positive,negative=ray_instance(lengths)
        cal=ColdCalibration(positive,negative,n)
        for q,z in prefix:
            output,_=cal.ask(q)
            assert label_lp(output,n,3)==z
        output,pivots=cal.ask(price)
        labels=label_lp(output,n,3)
        before=[market.pools[s].count for s in (1,-1)]
        after=list(market.followup_counts(price,labels))
        # Independent support-enumeration count, not the same fixed-type code.
        history=[*prefix,(price,labels)]
        for side,count in zip((1,-1),after):
            assert SymbolicPool(radius,side,0,n,history).count == count
        retention=F(after[0]*after[1],before[0]*before[1])
        assert retention <= F(1,4) and all(after)
        groups=compress_history(n,0,history)[0]
        circuits=verify_true_circuits(radius,lengths,
                 [{'price':q,'labels':z} for q,z in history])
        cases.append({'lengths':lengths,'price':price,'labels':labels,
                      'types_after':len(groups),'groups':groups,'before':before,
                      'after':after,'pair_retention':str(retention),
                      'true_circuit_audit':circuits,'calibration_restarts':cal.restarts,
                      'cutoff':cal.cutoff,'pivots':pivots})
    assert sorted(c['types_after'] for c in cases)==[5,5,6]
    return {'radius':radius,'dimension':n,'prefix':prefix,
            'third_quote_local_optimality_checks':local_checks,
            'third_round_cases':cases,
            'scope':'Real original-precision LP label replay; explicit valid circuit radius, not the published compressor uniform radius; direct original ray certificates already available.'}


def optimizer_regression():
    """Independent exact pricing implementation agrees on small markets."""
    from demand_search import DemandSearch
    checks = []
    for n,radius,z in [(3,2,(1,1,-1)),(3,3,(1,-1,-1)),
                       (4,2,(1,1,-1,-1)),(4,3,(1,-1,1,-1)),
                       (5,2,(1,1,1,-1,-1))]:
        history = [((0,)*n,z)]
        expected = DemandSearch(n,radius,history,(0,)).quote()
        price,stats = exact_quote(n,radius,history)
        assert price == expected
        checks.append({'dimension':n,'radius':radius,'quote':price,**stats})
    return checks


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--radius',type=int,default=64)
    p.add_argument('--lengths',type=int,nargs='+',default=[8,20])
    p.add_argument('--limit',type=int,default=20)
    p.add_argument('--out',default=None)
    p.add_argument('--self-check',action='store_true')
    p.add_argument('--stationary',action='store_true')
    p.add_argument('--higher-types',action='store_true')
    p.add_argument('--recompute-price',action='store_true')
    a=p.parse_args()
    result = (optimizer_regression() if a.self_check else
              stationary_four_type_probe() if a.stationary else
              higher_type_probe(a.recompute_price) if a.higher_types else
              trace(a.radius,a.lengths,a.limit,verbose=True))
    if a.out:
        Path(a.out).write_text(json.dumps(result,indent=2)+'\n')
    else:
        print(json.dumps(result,indent=2))

if __name__=='__main__':
    main()
