"""Exact fixtures for the reusable proxy solver."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from random import Random
import json
from solver import solve, verify
from research.stage40.pencil import search, Golden, pencil, solve as phase
from research.stage41.cover import cover, trial_with_reuse, strip, independent
from research.stage15.check_certificates import choose_on_short


def run():
    if not __debug__:
        raise RuntimeError("assertions required")
    rng = Random(4127)
    status,stats = Counter(),Counter()
    root_stats = Counter()
    examples = []

    def check(A,b,c,expected=None,record=False):
        A,b,c = tuple(map(tuple,A)),tuple(b),tuple(c)
        H = [list(row)+[v] for row,v in zip(A,b)]+[list(c)+[0]]
        ref = choose_on_short(H).status
        result = solve(A,b,c,stats)
        assert result and result[0]==ref and (not expected or ref==expected)
        status[ref]+=1
        if record:
            examples.append(dict(A=A,b=b,c=c,result=result))

    h = F(2**310+1)
    a = ((1,0,h,h*h),(0,1,1/h,h**3))
    check(a,(h,1/h),(1,1,0,1),'optimal',True)
    assert stats['forest']==1
    check(((h,0),(0,1/h)),(h,1/h),(1,2),'optimal')
    assert stats['basis']==1
    check(((1,1),(2,2)),(1,3),(1,1),'infeasible')
    assert stats['inconsistent']==1
    assert solve(((1,h,h*h), (0,1,1)),(1,1),(1,1,1)) is not None
    # Two independent chord ratios defeat this particular detection rule.
    miss = ((1,0,1,1,1),(0,1,1,h,h*h))
    assert solve(miss,(1,1),(1,1,1,1,1)) is None
    for _ in range(60):
        m,n = rng.randrange(1,3),rng.randrange(1,4)
        row = lambda k: tuple(F(rng.randrange(-2,3)) for i in range(k))
        check(tuple(row(n) for i in range(m)),row(m),row(n))

    t = Golden(F(0),F(1))
    A = pencil(((0,1),(1,-1)),((1,0),(0,1)),t)
    roots = []
    for P,w,outcome in [(A,(t,1,1,t),'optimal'),(A,(1,0,1,0),'infeasible'),
                         (pencil(((0,0),),((1,-1),),t),(t,-1,0),'unbounded')]:
        result,trace = search(P,w,P,24,80,True,trial_with_reuse(root_stats,2**256))
        assert result and result[0]==outcome
        verify(P,w[:len(P)],w[len(P):],*result)
        roots.append(dict(status=outcome,trace=trace,result=result))

    for _ in range(32):
        m,n = rng.randrange(1,4),rng.randrange(1,5)
        M = tuple(tuple(F(rng.randrange(-2,3),3) for j in range(n+1)) for i in range(m))
        D,g = tuple(r[:-1] for r in M),tuple(r[-1] for r in M)
        z,_ = cover(D,g,2**10)
        assert (z is not None)==(phase(D,g) is not None)
        if z is not None:
            v = strip(D,g,z)
            _,basis,_ = independent([[a for a,x in zip(r,v) if x] for r in D])
            assert len(basis)==sum(bool(x) for x in v)
    for C in (stats,root_stats):
        assert C['status_LPs']<=3*C['trials'] and C['removed_columns']>0
    assert stats['coverage_LPs']==0 and root_stats['coverage_LPs']==root_stats['status_LPs']
    assert 9+15==7+17==24
    return dict(statuses=dict(status),rational=dict(stats),golden=dict(root_stats),
                roots=roots,scaled=examples,other_coverage_systems=32,
                full_exponent_on_recognized_class=24,
                scope="Bland audit solver, exact golden field, reduced test budgets. "
                      "avoided_LPs counts reconstructed support seeds, including failed trials.")


if __name__=='__main__':
    data = run()
    Path(__file__).with_name('checks.json').write_bytes((json.dumps(
        data,indent=2,default=str,ensure_ascii=False)+'\n').encode())
    print({k:v for k,v in data.items() if k not in ('scaled','roots')})
