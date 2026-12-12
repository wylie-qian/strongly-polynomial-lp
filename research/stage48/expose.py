"""Compile any nonnegative solution of a skew game into at most n-1 swaps.
This is a certificate conversion. It needs the solution as input.
"""
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from research.stage48.skew import dot, exchange, unit


def verify(S,path,source):
    """Check and decode a short path using no hidden solution."""
    n = len(S)
    assert len(path)<n and 0<=source<n
    T = S
    free = list(range(n))
    for i,j in path:
        assert 0<=i<n and 0<=j<n and T[i][j]<0
        T = exchange(T,i,j)
        for t in i,j:
            free[t] = (free[t]+n)%(2*n)
    x = tuple(unit(source,n))
    y = tuple(row[source] for row in T)
    w = [F(0)]*(2*n)
    for i,k in enumerate(free):
        w[k],w[(k+n)%(2*n)] = x[i],y[i]
    assert min(w)>=0 and max(w)>0
    assert tuple(dot(r,w[:n]) for r in S)==tuple(w[n:])
    return tuple(w)


def compile_path(S, known):
    """Each swap erases at least one positive input, possibly two."""
    n = len(S)
    T = S
    x = list(map(F,known))
    y = [dot(r,x) for r in T]
    assert len(x)==n and min(x+y)>=0 and max(x)>0
    count = lambda: sum(z>0 for z in x)
    path = []
    pushes = 0
    sizes = [count()]
    while True:
        j = next(i for i in range(n) if x[i]>0)
        assert y[j]==0
        candidates = [(y[i]/(-T[i][j]),i) for i in range(n) if T[i][j]<0]
        if not candidates:
            assert len(path)<sizes[0]
            verify(S,path,j)
            return dict(path=path,source=j,sizes=sizes,pushes=pushes)
        t,i = min(candidates)
        pushes += int(t>0)
        x[j]+=t
        y = [u+t*r[j] for u,r in zip(y,T)]
        assert min(y)>=0 and y[i]==y[j]==0
        T = exchange(T,i,j)
        for k in i,j:
            x[k],y[k] = y[k],x[k]
        assert [dot(r,x) for r in T]==y and min(x+y)>=0
        path.append((i,j))
        assert 0<count()<sizes[-1]
        sizes.append(count())
