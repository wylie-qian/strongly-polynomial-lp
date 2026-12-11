"""Verified original-coefficient exit for a dense matrix pencil or normalized chart."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from research.stage40.driver import solve_pencil, detect
from research.stage41.cover import dot, unit, trial_with_reuse


def reduction(A,b):
    m,n = len(A),len(A[0])
    R = [list(row)+list(unit(i,m)) for i,row in enumerate(A)]
    k = 0
    for j in range(n):
        i = next((i for i in range(k,m) if R[i][j]),None)
        if i is None:
            continue
        R[k],R[i] = R[i],R[k]
        R[k] = [F(1)*x/R[k][j] for x in R[k]]
        for i in range(m):
            if i!=k:
                R[i] = [x-R[i][j]*y for x,y in zip(R[i],R[k])]
        k += 1
    for r in R[k:]:
        v = dot(r[n:],b)
        if v:
            return None,tuple(-F(1)*x/v for x in r[n:])
    return tuple(tuple(r[:n]) for r in R[:k]),tuple(tuple(r[n:]) for r in R[:k])


def forest(A,H):
    m,n = len(A),len(A[0])
    graph = [[] for _ in range(m+n)]
    for i,row in enumerate(A):
        for j,x in enumerate(row):
            if x:
                graph[i].append((m+j,abs(x)))
                graph[m+j].append((i,abs(x)))
    scale = [None]*(m+n)
    for start in range(m+n):
        if scale[start] is not None:
            continue
        scale[start] = F(1)
        todo = [start]
        while todo:
            i = todo.pop()
            for j,x in graph[i]:
                if scale[j] is None:
                    scale[j] = F(1)/(scale[i]*x)
                    todo.append(j)
    M = tuple(tuple(scale[i]*x*scale[m+j] for j,x in enumerate(r)) for i,r in enumerate(A))
    H = tuple(tuple(scale[i]*x for x in r) for i,r in enumerate(H))
    return M,H,tuple(scale[m:])


def verify(A,b,c,status,cert):
    if status=='infeasible':
        y, = cert
        assert dot(y,b)==-1 and all(dot(y,col)>=0 for col in zip(*A))
    else:
        x = cert[0]
        assert min(x)>=0 and tuple(dot(r,x) for r in A)==b
        if status=='unbounded':
            v = cert[1]
            assert min(v)>=0 and dot(c,v)==-1 and all(dot(r,v)==0 for r in A)
        else:
            assert status=='optimal'
            _,y,s = cert
            assert all(dot(y,col)+v==z for col,v,z in zip(zip(*A),s,c,strict=True))
            assert dot(c,x)==dot(b,y) and min(s)>=0
            assert all(u*v==0 and u+v>0 for u,v in zip(x,s,strict=True))
    return status,cert


def solve(A,b,c,stats=None):
    """Return None outside the recognized class. Fall back to the general route there."""
    if not __debug__:
        raise RuntimeError("assertions required")
    stats = Counter() if stats is None else stats
    A,b,c = tuple(map(tuple,A)),tuple(b),tuple(c)
    m,n = len(b),len(c)
    assert m and n and len(A)==m and all(len(r)==n for r in A)
    def factory(data):
        if data is None:
            return trial_with_reuse(stats)
        D,h,p = data
        return trial_with_reuse(stats,1 << (128*(D+1)*(h+p+10)))

    I = tuple(unit(i,m) for i in range(m))
    P,H = reduction(A,b)
    if P is None:
        stats["inconsistent"]+=1
        return verify(A,b,c,'infeasible',(H,))
    for tag,M,R,scales in [('raw',A,I,(1,)*n),('basis',P,H,(1,)*n),
                           ('forest',*forest(P,H)) if P else ('empty',(),(),())]:
        if not M:
            continue
        representation = detect(M)
        if representation is None:
            continue
        stats[tag]+=1
        status,values = solve_pencil(*representation,tuple(dot(r,b) for r in R),
                                     tuple(x*y for x,y in zip(c,scales)),trial_factory=factory)
        def primal(v):
            return tuple(x*y for x,y in zip(v,scales))
        def dual(v):
            return tuple(dot(col,v) for col in zip(*R))
        if status=='infeasible':
            cert = (dual(values[0]),)
        elif status=='unbounded':
            cert = tuple(map(primal,values))
        else:
            x,y,s = values
            cert = primal(x),dual(y),tuple(F(1)*v/q for v,q in zip(s,scales))
        return verify(A,b,c,status,cert)
    return None
