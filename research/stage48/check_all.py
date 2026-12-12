"""Replay the original LP entry, graph checks, and general-position obstruction."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from random import Random
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from research.stage46.check_all import cases, dense, phase_one, certificate_systems
from research.stage48.skew import solve, cover, exchange, components, dot, kernel, initial, equations, local
from research.stage48.expose import compile_path,verify
from research.stage48.hard import obstruction, downhill, hard, dense_lp


def check_games():
    counts = Counter()
    rng = Random(4848)
    for n in range(2,13):
        for _ in range(15):
            T = [[F(rng.choice((-1,0,0,0,1)))*rng.randrange(1,5)
                  for j in range(n)] for i in range(n)]
            B = tuple(tuple(T[i][j]-T[j][i] for j in range(n)) for i in range(n))
            log = dict(blocks=[])
            v = cover(B,phase_one,0,log)
            assert len(v)==2*n
            cert = compile_path(B,v[:n])
            verify(B,cert['path'],cert['source'])
            counts['path_exchanges']+=len(cert['path'])
            counts['path_pushes']+=cert['pushes']
            counts['games'] += 1
            counts['backend_calls'] += sum(tag=='backend' for k,tag,r in log['blocks'])
            # Verify SCCs independently by transitive closure.
            reach = [{i}|{j for j in range(n) if B[j][i]>0} for i in range(n)]
            for j in range(n):
                for row in reach:
                    if j in row:
                        row.update(reach[j])
            comps = components(B,range(n))
            labels = {j:k for k,g in enumerate(comps) for j in g}
            assert all((labels[i]==labels[j])==(i in reach[j] and j in reach[i])
                       and (j not in reach[i] or labels[i]<=labels[j])
                       for i in range(n) for j in range(n))
            x = [F(rng.randint(-5,5)) for _ in range(n)]
            y = [dot(r,x) for r in B]
            for i,j in combinations(range(n),2):
                if B[i][j]:
                    C = exchange(B,i,j)
                    assert exchange(C,i,j)==B
                    a,b = x[:],y[:]
                    for t in (i,j):
                        a[t],b[t] = b[t],a[t]
                    assert [dot(r,a) for r in C]==b
                    counts['swaps']+=1
    return counts


def suite():
    tally = Counter()
    for inst in list(cases())+list(dense()):
        expected = next(s for s,E,g in certificate_systems(*inst) if phase_one(E,g) is not None)
        status,proof,log = solve(*inst,phase_one)
        assert status==expected
        tally[status]+=1
        tally['exchanges']+=sum(len(row['exchanges']) for row in log['charts'])
        tally['direct']+=all(kind!='backend' for k,kind,r in log['blocks'])
        tally.update(kind for k,kind,r in log['blocks'])
        assert sum(k for k,kind,r in log['blocks'])<=2*(len(inst[2])+1)
        # Keep an independent run without exchanges and no fixed-size LP allowance.
        other,_,audit = solve(*inst,phase_one,search=False,cap=0)
        assert other==expected
        tally['backend_without_swaps_or_small']+=sum(kind=='backend' for k,kind,r in audit['blocks'])
    return tally


def audit():
    assert __debug__
    good = []
    for n in (4,5,8,12,16):
        status,_,log = solve(*downhill(n))
        assert status=='optimal' and log['charts'][0]['exchanges']==[(i,i+n) for i in range(n-1)]
        assert all(kind=='singleton' for k,kind,r in log['blocks'])
        assert solve(*downhill(n),search=False)[0]=='unresolved'
        good.append(dict(size=2*n, scores=log['charts'][0]['scores']))
    hard_log = obstruction()
    for m in (1,2):
        inst = hard(m)
        status,proof,log = solve(*inst,phase_one,sweep=False)
        assert status in ('infeasible','optimal') and log['blocks']==[(12*m,'backend',12*m)]
        hard_log['status_'+str(m)]=status
        rows, rhs, cost = inst
        M = tuple((*r,-a) for r,a in zip(rows,rhs))
        _, S = initial(M,equations(M,cost),12*m)
        x, _ = local(S,phase_one,0)
        proof = compile_path(S,x)
        assert 2<=len(proof['path'])<12*m
        verify(S,proof['path'],proof['source'])
        hard_log['path_'+str(m)] = proof
    for m in (1,2,3):
        inst = hard(m,generic=m<=2)
        status,_,log = solve(*inst)
        assert status=='infeasible' and log['pending']==0
        record = log['charts'][0]['sweep']
        assert record and not log['charts'][0]['exchanges']
        hard_log['blind_'+str(m)] = record
    # Both fixed scans fail here even though a short path exists.
    C = ((-2, 2, 3, 2, 1, -7), (-1, 3, 7, -3, 7, -7),
         (1, -2, 3, 1, 1, -3), (2, 3, -7, -1, -7, 1),
         (7, 3, 7, 3, -3, -1), (-3, -1, -7, 2, -1, 3))
    D,b,c = dense_lp(C)
    status,_,log = solve(D,b,c)
    assert status=='unresolved' and log['pending']==12 and not log['charts'][0]['sweep']
    M = tuple((*r,-a) for r,a in zip(D,b))
    _, S = initial(M,equations(M,c),12)
    x, _ = local(S,phase_one,0)
    cert = compile_path(S,x)
    verify(S,cert['path'],cert['source'])
    status,_,back = solve(D,b,c,phase_one)
    assert status!='unresolved'
    hard_log['blind_failure']=dict(matrix=C, guided=cert, status=status, pending=log['pending'])
    # Check all maximal minors of the smallest generic dense instance.
    D,b,_ = hard(1)
    M = tuple((*r,-a) for r,a in zip(D,b))
    ncheck = 0
    for sub in combinations(range(12),6):
        assert not kernel([tuple(row[j] for j in sub) for row in M],6)
        ncheck += 1
    rates = json.loads((HERE.parent/'stage47'/'rates.json').read_text())
    cost = {}
    for key,val in [('mixed',rates['general']['mixed']['total']),
                    ('market_bits',rates['general']['market_bits']['total']),
                    ('quotes',rates['general']['mixed']['physical_quotes_over_all_epochs'])]:
        e = 1+F(7,10)*(F(val)-1)
        assert e<30
        cost[key] = dict(general=val, if_max_block_at_most_N_pow_point7=str(e))
    return dict(original_lp=suite(), skew=check_games(), descending=good, obstruction=hard_log,
                generic_minors=ncheck, cost=cost,
                scope='The small Phase I backend checks certificates. The runtime ledger uses Stage 47.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    data = json.loads(json.dumps(audit()))
    assert data==json.loads((HERE/'checks.json').read_text(encoding='utf-8'))
    print(data['original_lp'])
    print(data['skew'])
    print(data['obstruction'])
