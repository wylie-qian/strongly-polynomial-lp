"""Tests for the direct LP entry, the cyclic alternative and the folding obstruction."""
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import json, sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
from research.stage45.reflection import (F,solve,unit,reflection,affine_space,dot,
                                         anchor,certificate_systems,pair_guard)
from research.stage45.folding import glued,trace,knots
from research.stage45.barrier import verify
from research.stage40.pencil import solve as phase_one


def cycle():
    # Naively flipping every violated sign does not implement continuation.
    W=((-6,1,4,-1),(8,1,5,-8))
    H=affine_space([(*row,0) for row in W],4)[1]
    G,L=reflection(H,4)
    rate=F(999999,1000000)
    s=(1,)*4
    seen=[]
    while s not in seen:
        seen.append(s)
        E=[tuple(int(i==j)-rate*s[i]*F(G[i][j],L) for j in range(4))+(-1,)
           for i in range(4)]
        z,free=affine_space(E,4)
        assert not free
        yy=[dot(row,z) for row in G]
        assert all(yy)
        s=tuple(1 if a>0 else -1 for a in yy)
    assert len(seen)-seen.index(s)==3
    return dict(discount=str(rate),signs=seen,returns_to=seen.index(s))


def cases():
    yield ((1,1),),(1,),(1,2)
    yield ((1,-1),),(1,),(-1,-1)
    yield ((1,1),),(-1,),(1,2)
    yield ((0,0),),(0,),(0,0)
    yield ((1,2,3),(2,4,6)),(4,8),(1,2,3)
    v=F(1,2**174+3)
    yield ((1,1),(1,1+v)),(2,2+v),(v,-1)
    rng=Random(45001)
    for _ in range(45):
        m=rng.randrange(1,4)
        n=rng.randrange(1,4)
        r=lambda: F(rng.randrange(-3,4),rng.randrange(1,5))
        yield tuple(tuple(r() for j in range(n)) for i in range(m)),tuple(
            r() for i in range(m)),tuple(r() for j in range(n))


def audit():
    counts=Counter()
    naive=cycle()
    examples=[]
    for i,(A,b,c) in enumerate(cases()):
        status,proof,log=solve(A,b,c)
        reference=next(name for name,E,rhs in certificate_systems(A,b,c)
                       if phase_one(E,rhs) is not None)
        assert reference==status
        counts[status]+=1
        counts['visits']+=sum(row[2] for row in log)
        counts['systems']+=len(log)
        counts['guard_exits']+=sum(row[2]==0 for row in log)
        if i<6:
            examples.append(dict(status=status,certificate=proof,visits=log))
            # Force continuation to the full ray, even on sparse instances.
            assert solve(A,b,c,early=False,paired=False,guard=False)[0]==reference
    assert solve(((1,1),),(1,),(1,2),budget=0,guard=False)[0]=='unresolved'
    for row in product((-1,0,1),repeat=3):
        for t in range(3):
            expected=phase_one((row,unit(t,3)),(0,1)) is not None
            for early,paired in ((False,False),(True,True)):
                side,g,num=anchor((row,),3,t,guard=False,paired=paired,early=early)
                assert expected==(side==1) and g[t]==1 and num<=2*2**3
                counts['anchor_tests']+=1
    folds=[trace(k) for k in range(1,5)]
    pair=[]
    for k in range(1,5):
        M,n=glued(k,F(1,2**(12*k+36)))
        assert anchor(M,n,n-1,budget=0)[0]==-1
        S,m=glued(k,F(1,2**(12*k+36)),True)
        G,L=reflection(S,m)
        assert pair_guard(G,L,m-1) is None
        assert anchor(S,m,m-1,budget=0)[0]==-1
        pair.append(dict(k=k,n=n,split_n=m,guarded=0))
    return dict(tree_barrier=verify(),counts=counts,examples=examples,simultaneous_flip_cycle=naive,
                folds=folds,larger_exact_knot_count=knots(9),glued_guard=pair,
                scope='Exact finite checks. Phase I is used only for comparison.')


if __name__=='__main__':
    result=json.loads(json.dumps(audit(),default=str))
    assert result==json.loads((HERE/'checks.json').read_text(encoding='utf-8'))
    print(result['counts'])
    print(result['folds'])
