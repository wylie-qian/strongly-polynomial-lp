"""Exact base graph certificate, its dense blow-ups, and a descending family."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from research.stage48.skew import (components, exchange, kernel, unit, affine_space,
                                   solve, dot)

A = ((-3, 7, -7, -7, 1, -2), (1, -2, -2, -2, -7, 2),
     (-1, 7, 2, 2, -2, -2), (-2, -7, 3, 3, 7, -2),
     (-1, -3, -2, 3, 3, -7), (-1, -7, 3, -2, 7, -3))
DELTA = F(1,10**6)


def chart_of(G):
    k = len(G)
    return (tuple((F(0),)*k+tuple(map(F,r)) for r in G)+
            tuple(tuple(-x for x in r)+(F(0),)*k for r in zip(*G)))


def dense_lp(G):
    """Invertible row mixing of [I,-G]. The last column is -b."""
    k = len(G)
    M = tuple(tuple(unit(i,k))+tuple(-x for x in row) for i,row in enumerate(G))
    # T = I + e 1^T for e=1/2^12. Every nonzero entry keeps its sign in
    # small instances. Use e/k for a uniform bound as k grows.
    v = tuple(sum(col,F(0))/(4096*k) for col in zip(*M))
    H = tuple(tuple(a+b for a,b in zip(r,v)) for r in M)
    assert all(all(r) for r in H)
    return tuple(r[:-1] for r in H),tuple(-r[-1] for r in H),(F(0),)*(2*k-1)


def hard(m, generic=True):
    assert m>=1
    ids = tuple((i,F(j,m)) for i in range(6) for j in range(m))
    G = tuple(tuple(A[i][j]*(1+DELTA*u*j)*(1+DELTA*v*i)
                    for j,v in ids) for i,u in ids)
    if generic:
        # All square minors are nonzero (see the rational-root proof).
        k = len(G)
        D = (10**6*m)**2
        L = (k+1)**(2*k*k)
        assert k**(k-1)*10**12*m <= D*L
        assert all((D*x).denominator==1 for row in G for x in row)
        G = tuple(tuple(x+F((j+1)**i,D*L) for j,x in enumerate(row))
                  for i,row in enumerate(G))
    return dense_lp(G)


def downhill(n):
    return dense_lp(tuple(tuple(F((n+1)*(i==j)-1) for j in range(n)) for i in range(n)))


def reaches_all(S):
    # Check using repeated reachability from every vertex, independently of SCC.
    for i in range(len(S)):
        seen = {i}
        todo = [i]
        while todo:
            x = todo.pop()
            for j,r in enumerate(S):
                if r[x]>0 and j not in seen:
                    todo.append(j)
                    seen.add(j)
        assert len(seen)==len(S)
    assert len(components(S,range(len(S))))==1


def obstruction():
    B = chart_of(A)
    reaches_all(B)
    for i,j in product(range(6),repeat=2):
        reaches_all(exchange(B,i,6+j))
    for rows in (A,tuple(zip(*A))):
        for r in rows:
            for k in range(6):
                signs = [a*(j-k) for j,a in enumerate(r)]
                assert min(signs)<0<max(signs)
    assert not kernel(A,6)
    inverse_columns = tuple(affine_space([(*r,-x) for r,x in zip(A,unit(i,6))],6)[0]
                            for i in range(6))
    for i,c in enumerate(inverse_columns):
        assert tuple(dot(r,c) for r in A)==unit(i,6)
    inv = max(sum(map(abs,r)) for r in zip(*inverse_columns))
    # A nonzero base 2x2 minor has magnitude at least 1. The sup norm
    # bound on inverse(A) excludes a positive kernel even after replication.
    error = 7*((1+5*DELTA)**2-1)
    assert 2*error*(14+error)<1 and 6*inv*error<1
    assert 40*F(1,10**12)<DELTA
    tested = []
    for m in (1,2,3):
        status,_,log = solve(*hard(m, generic=m<=2),sweep=False)
        assert status=='unresolved' and log['pending']==12*m
        assert log['charts'][0]['exchanges']==[]
        tested.append(log['pending'])
    return dict(single_exchanges=36, clone_sign_checks=72, inverse_norm=str(inv),
                perturbation=str(error), full_size_pending=tested)
