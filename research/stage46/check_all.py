"""Exact regression tests for the two solver entries and the obstructions."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
from random import Random
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from research.stage45.check_all import cases, phase_one, certificate_systems
from research.stage45 import reflection as old
from research.stage46 import fast, hard, mask
from research.stage46.paired import F, solve


def cells():
    rng = Random(730154)
    count = 0
    for n in range(1, 6):
        for _ in range(4):
            H = tuple(tuple(rng.randint(-3,3) for j in range(n))
                      for i in range(rng.randint(0,n)))
            G,L = fast.reflection(H,n)
            assert (G,L) == old.reflection(H,n)
            P = fast.Path(G,L,0)
            for s in product([1,-1], repeat=n):
                for j,x in enumerate(s):
                    if P.s[j] != x:
                        P.flip(j)
                for i in range(n):
                    P.t = i
                    f,w = old.chamber(G,L,s,i)
                    assert P.read() == (f, tuple((x>0)-(x<0) for x in w))
                    count += 1
            for t in range(n):
                assert fast.anchor(H,n,t,guard=False) == old.anchor(H,n,t,guard=False)
    return count


def dense():
    rng = Random(461)
    for n in (4,5,6):
        for _ in range(12):
            f = lambda: rng.randint(-10,10)
            A = tuple(tuple(f() for j in range(n)) for i in range(n//2))
            yield A,tuple(f() for row in A),tuple(f() for j in range(n))


def suite(inputs):
    tally, example = Counter(), {}
    for A,b,c in inputs:
        status, proof, log = solve(A,b,c)
        ref = next(s for s,E,h in certificate_systems(A,b,c) if phase_one(E,h) is not None)
        assert ref == status
        tally[status] += 1
        tally['systems'] += log['systems']
        tally['visits'] += log['visits']
        tally['flags_only'] += all(step[1]=='flag' for step in log['steps'])
        if log['visits']:
            if not example:
                example = dict(A=A,b=b,c=c,status=status,proof=proof,log=log)
                assert solve(A,b,c,budget=log['visits']-1)[0] == 'unresolved'
                assert solve(A,b,c,budget=log['visits'])[0] == status
            s, _, reduced = solve(A,b,c,budget=0,complete=phase_one)
            assert s == status and reduced['residuals']
            tally['completion_calls'] += len(reduced['residuals'])
    return dict(counts=tally, first_path=example)


def audit():
    assert __debug__
    folds = []
    for k in range(1,6):
        delta = F(1,2**(12*k+36))
        A,b,c = hard.embed(k, delta, 2**(128*k))
        status, (x,y,s), log = solve(A,b,c,budget=0)
        assert status == 'optimal' and log['steps'] == [(len(c)+1,'flag',len(c)+1)]
        assert sum(v>0 for v in x) == 5*k+7
        assert sum(v>0 for v in s) == 5*k+3
        if k <= 2:
            prev,_,trace = old.solve(A,b,c,budget=0)
            assert prev == 'unresolved' and trace[0][0] == 'infeasible'
        folds.append(dict(k=k, equations=len(A), variables=len(c), active_sets=hard.knots(k,delta),
                          new_steps=log['steps'], original_guard_tested=k<=2))
    return dict(baseline=suite(cases()), dense=suite(dense()), chambers=cells(),
                folds=folds, masks=[mask.check(1),mask.check(2)],
                scope='Finite guards and exact KKT checks. No numerical threshold for arbitrary k.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    result = json.loads(json.dumps(audit(),default=str))
    assert result == json.loads((HERE/'checks.json').read_text(encoding='utf-8'))
    for label in ('baseline','dense'):
        print(label, result[label]['counts'])
    print('chamber comparisons',result['chambers'],'folds',len(result['folds']),'masks',result['masks'])
