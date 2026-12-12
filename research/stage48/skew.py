"""Solve a standard LP by removing source components of a skew chart.

The optional complete(E, b) solves E*x=b, x>=0. Small games use exact Phase I
with a fixed size cap. With no backend a large irreducible game returns
'unresolved', never a claimed certificate. The theoretical backend is Stage 47.
"""
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage46.paired import (affine_space, dot, unit, kernel, equations,
                                     completion_system, pack, validate)
from research.stage40.pencil import solve as phase_one


def initial(M, H, p):
    """Choose d on pivot columns of M, z on all other columns."""
    rows = [list(r) for r in M]
    piv = set()
    for col in range(p):
        k = len(piv)
        j = next((a for a in range(k,len(rows)) if rows[a][col]), None)
        if j is None:
            continue
        piv.add(col)
        rows[k], rows[j] = rows[j], rows[k]
        r = rows[k]
        for i in range(k+1,len(rows)):
            if rows[i][col]:
                t = rows[i][col]/r[col]
                rows[i] = [a-t*b for a,b in zip(rows[i],r)]
    free = tuple(i+p if i in piv else i for i in range(p))
    return free,chart(H,free)


def chart(H,free):
    p = len(free)
    order = tuple((i+p)%(2*p) for i in free)+free
    B = kernel([tuple(r[i] for i in order) for r in H], 2*p)
    assert len(B)==p and all(v[p:]==unit(j,p) for j,v in enumerate(B))
    S = tuple(zip(*(v[:p] for v in B)))
    assert all(S[i][j]==-S[j][i] for i in range(p) for j in range(p))
    return S


def exchange(S, a, b):
    """Exchange input and output on two indices, using the old 2x2 inverse."""
    n, v = len(S), S[a][b]
    assert v
    # y_a=v*x_b+S[a,R]*x_R and y_b=-v*x_a+S[b,R]*x_R.
    row_a = tuple(-1/v if j==b else S[b][j]/v if j!=a else F(0) for j in range(n))
    row_b = tuple(1/v if j==a else -S[a][j]/v if j!=b else F(0) for j in range(n))
    return tuple(row_a if i==a else row_b if i==b else tuple(
        (S[i][j] if j not in (a,b) else 0)+S[i][a]*row_a[j]+S[i][b]*row_b[j]
        for j in range(n)) for i in range(n))


def components(S, live):
    """Nonrecursive Kosaraju. Arc j -> i means S[i,j]>0. Sources first."""
    seen, finish = set(), []
    for v in live:
        if v in seen:
            continue
        stack = [(v,False)]
        while stack:
            x,done = stack.pop()
            if done:
                finish.append(x)
            elif x not in seen:
                seen.add(x)
                stack.append((x,True))
                stack.extend((j,False) for j in live if S[j][x]>0 and j not in seen)
    seen = set()
    out = []
    for v in reversed(finish):
        if v in seen:
            continue
        seen.add(v)
        stack,block = [v],[]
        while stack:
            x = stack.pop()
            block.append(x)
            for j in live:
                if S[x][j]>0 and j not in seen:
                    seen.add(j)
                    stack.append(j)
        out.append(tuple(sorted(block)))
    return tuple(out)


def select(H, free, S, search=True):
    """Strict descent of the sum of squared component sizes."""
    n = len(S)
    def profile(B):
        return tuple(sorted(map(len,components(B,range(n))),reverse=True))
    def score(profile):
        return sum(k*k for k in profile)
    original = best = profile(S)
    path, scores = [], [score(best)]
    while search and best[0]>1:
        choice = None
        edges = sorted((-abs(S[a][b]),a,b) for a in range(n)
                       for b in range(a+1,n) if S[a][b])
        for _,a,b in edges:
            U = exchange(S,a,b)
            sizes = profile(U)
            if score(sizes)<score(best):
                best,choice,T = sizes,(a,b),U
                break
        if choice is None:
            break
        free = tuple((f+n)%(2*n) if j in choice else f for j,f in enumerate(free))
        # Rebuild from original equations. Do not carry pivot expression trees.
        S = chart(H,free)
        assert S==T
        path.append(choice)
        scores.append(score(best))
        assert scores[-1]<scores[-2]
    return free,S,dict(before=original, after=best, exchanges=path, scores=scores)


def sweep_source(H, free, S, record):
    """Try two fixed pivot orders from a single strongly connected chart.
    These paths require no known solution. Accept only a genuine source.
    """
    n = len(S)
    if len(record['after'])!=1 or n<=1:
        return free,S
    record['sweep'] = None
    for mode in ('strongest','first'):
        T = S
        f = list(free)
        path = []
        used = set()
        for j in range(n):
            if j in used or len(path)==n-1:
                continue
            candidates = [i for i in range(n) if T[i][j]<0]
            if not candidates:
                break
            i = min(candidates,key=lambda i:T[i][j]) if mode=='strongest' else candidates[0]
            for k in (i,j):
                f[k]=(f[k]+n)%(2*n)
            used.update((i,j))
            path.append((i,j))
            # The exact rational test implementation reduces fractions.
            # One may instead rebuild chart(H,f) at each step.
            T = exchange(T,i,j)
            source = next((a for a in range(n) if all(r[a]>=0 for r in T)),None)
            if source is not None:
                assert T==chart(H,tuple(f))
                record['sweep'] = dict(rule=mode, path=path, source=source,
                                        sizes=tuple(map(len,components(T,range(n)))))
                return tuple(f),T
    return free,S


def local(B, complete, cap):
    q = len(B)
    if q==1:
        return (F(1),),'singleton'
    basis = kernel(B,q)
    for v in basis:
        if min(v)>0 or max(v)<0:
            return tuple(abs(x) for x in v),'kernel'
    if q>cap and complete is None:
        return None,'unresolved'
    H = tuple(tuple(-x for x in row)+tuple(unit(i,q)) for i,row in enumerate(B))
    E,rhs = completion_system(H,q)
    procedure = phase_one if q<=cap else complete
    w = procedure(E,rhs)
    assert w is not None and len(w)==3*q and min(w)>=0 and tuple(dot(r,w) for r in E)==rhs
    return tuple(map(F,w[:q])),('small' if q<=cap else 'backend')


def cover(S, complete, cap, log):
    n = len(S)
    live = tuple(range(n))
    layers = []
    while live:
        I = components(S,live)[0]
        outside = set(live)-set(I)
        assert all(S[i][j]>=0 for i in outside for j in I)
        B = tuple(tuple(S[i][j] for j in I) for i in I)
        v,kind = local(B,complete,cap)
        if v is None:
            log['pending']=len(I)
            return None
        x = [F(0)]*n
        for i,t in zip(I,v):
            x[i] = t
        y = tuple(dot(r,x) for r in S)
        assert all(x[i]+y[i]>0 for i in I)
        assert all(x[i]>=0 and y[i]>=0 and x[i]*y[i]==0 for i in live)
        # A covered positive input cannot see a remaining input through an edge.
        new = tuple(i for i in live if not x[i] and not y[i])
        assert all(S[j][i]==0 for i in I if x[i] for j in new)
        layers.append(tuple(x)+y)
        log['blocks'].append((len(I),kind,len(live)-len(new)))
        live = new
    u = pack(layers)
    assert all(dot(row,u[:n])==u[n+i] for i,row in enumerate(S))
    assert all(a*b==0 and a+b>0 for a,b in zip(u[:n],u[n:]))
    return u


def solve(A,b,c,complete=None,*,cap=6,search=True,sweep=True):
    """min c*x subject to A*x=b, x>=0. Return status, exact proof, trace."""
    if not __debug__:
        raise RuntimeError("run without -O")
    A = tuple(tuple(map(F,r)) for r in A)
    b,c = tuple(map(F,b)),tuple(map(F,c))
    assert A and c and len(A)==len(b) and all(len(r)==len(c) for r in A)
    assert 0<=cap<=6
    log = dict(charts=[],blocks=[],pending=0)
    p = len(c)+1
    M = tuple((*r,-a) for r,a in zip(A,b))
    def run(cost):
        H = equations(M,cost)
        free,S,record = select(H,*initial(M,H,p),search)
        if search and sweep:
            free,S = sweep_source(H,free,S,record)
        log['charts'].append(record)
        v = cover(S,complete,cap,log)
        if v is None:
            return None
        u = [F(0)]*(2*p)
        for i,f in enumerate(free):
            u[f],u[(f+p)%(2*p)] = v[i],v[i+p]
        assert min(u)>=0 and all(dot(r,u)==0 for r in H)
        assert all(a*b==0 and a+b>0 for a,b in zip(u[:p],u[p:]))
        x,t,s,r = tuple(u[:p-1]),u[p-1],tuple(u[p:-1]),u[-1]
        d = tuple(a-t*q for a,q in zip(s,cost))+(r+dot(cost,x),)
        y = affine_space([(*row,-a) for row,a in zip(zip(*M),d,strict=True)],len(b))[0]
        assert r==-dot(cost,x)-dot(b,y)
        return x,t,s,y

    def signed(y):
        return tuple(max(a,0) for a in y)+tuple(max(-a,0) for a in y)

    def infeasible(y):
        z = signed(tuple(a/(-dot(b,y)) for a in y))
        return 'infeasible',validate(A,b,c,'infeasible',z),log

    ans = run(c)
    if ans is None:
        return 'unresolved',None,log
    x,t,s,y = ans
    if t>0:
        scale = max(F(1),1/t,*(1/(a+d) for a,d in zip(x,s)))
        z = tuple(scale*a for a in x+signed(tuple(-v for v in y))+s+(t,))
        return 'optimal',validate(A,b,c,'optimal',z),log
    if dot(b,y)<0:
        return infeasible(y)
    assert dot(c,x)<0
    ans = run((F(0),)*len(c))
    if ans is None:
        return 'unresolved',None,log
    v,h,_,y = ans
    if not h:
        return infeasible(y)
    z = tuple(a/h for a in v)+tuple(a/(-dot(c,x)) for a in x)
    return 'unbounded',validate(A,b,c,'unbounded',z),log
