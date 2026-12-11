"""Arbitrary rational LP entry. The residual solver is an exact fixture backend.
The theoretical residual budget uses the Stage 39 general algorithm.
"""
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from research.stage28.univariate import certificate_systems, validate, floor_scaled
from research.stage31.alternative import affine_space, unit, dot
from research.stage34.alternative import bounded_chart, conformal_circuits, kernel_support
from research.stage36.labels import max_lp
from research.stage40.pencil import solve as phase_one


def kernel(M,n):
    return affine_space(tuple((*r,0) for r in M),n)[1]


def linear(rows,coef,n):
    return tuple(sum((v*r[i] for r,v in zip(rows,coef,strict=True)),F(0)) for i in range(n))


def probe(M,n,K,log):
    """Return a verified witness on +1 or -1, or a mixed circuit on +1."""
    J = bounded_chart(M,n)
    q = len(J.rows)
    eps = F(1,64*n*K)
    den = 1 << (n*eps.denominator).bit_length()
    B = tuple(tuple(F(floor_scaled(x,den,2),den) for x in r) for r in J.rows)
    x,val,_,dual = max_lp(B+tuple(tuple(-v for v in r) for r in B)+
                          tuple(unit(i,n) for i in range(n)),(eps,)*(2*q)+(1,)*n,
                          (1,)*n,return_dual=True)
    log['boxes']+=1
    if val < F(1,2):
        y = linear(J.rows,[dual[i]-dual[q+i] for i in range(q)],n)
        assert min(y)>F(1,4)
        log['strict_dual']+=1
        return -1,y
    z = list(x)
    for i,row in zip(J.basis,J.rows):
        z[i] -= dot(row,x)
    assert all(dot(r,z)==0 for r in M)
    if min(z)>=0:
        assert max(z)>0
        return 1,tuple(z)
    best = None
    for g in conformal_circuits(J.rows,z):
        if min(g)>=0:
            log['atom']+=1
            return 1,g
        if max(g)>0:
            a = sum(v for v in g if v>0)
            b = -sum(v for v in g if v<0)
            if a > K*b:
                best = tuple(v/a for v in g)
    assert best is not None
    return 0,best


def balance(g,h):
    """A single diagonal simultaneously removes the two directed imbalances."""
    assert dot(g,h)==0
    i,j = next((i,j) for i,x in enumerate(g) if x<0 for j,y in enumerate(h) if y<0 and i!=j)
    d = [F(1)]*len(g)
    n = len(g)
    d[i],d[j] = -n*max(g)/g[i],-h[j]/(n*max(h))
    G = [x*s for x,s in zip(g,d)]
    H = [x/s for x,s in zip(h,d)]
    assert sum(G)<=0 and sum(H)<=0 and G[i]<=-1 and H[j]<=-1
    return tuple(d)


def fixed_update(M,d,g,h):
    """Recompute the two ratios from unscaled minor equations."""
    n = len(d)
    i,j = next((i,j) for i,x in enumerate(g) if x<0 for j,y in enumerate(h) if y<0 and i!=j)
    k,l = g.index(max(g)),h.index(max(h))
    def ratio(E,c,a,b):
        S = tuple(u for u,v in enumerate(c) if v)
        (v,) = kernel_support(E,S)
        return abs(v[S.index(a)]/v[S.index(b)])
    out = list(d)
    out[i] = n*d[k]*ratio(M,g,k,i)
    out[j] = d[l]*ratio(kernel(M,n),h,j,l)/n
    assert tuple(out)==tuple(x*y for x,y in zip(d,balance(g,h)))
    return tuple(out)


def two_rays(x,y):
    """Return a nonzero nonnegative x+t*y if one exists for t>=0."""
    lo,hi = F(0),None
    for a,b in zip(x,y,strict=True):
        if b>0:
            lo = max(lo,-a/b)
        elif b<0:
            hi = -a/b if hi is None else min(hi,-a/b)
        elif a<0:
            return None
    if hi is not None and lo>hi:
        return None
    z = tuple(a+lo*b for a,b in zip(x,y))
    assert min(z)>=0
    return z if max(z)>0 else None


def attempt(M,n,K,log,retries=None):
    """At each update a scale is a previous scale times one fixed circuit ratio."""
    d = (F(1),)*n
    limit = n if retries is None else retries
    history = {1:[], -1:[]}
    for trial in range(limit+1):
        E = tuple(tuple(x/s for x,s in zip(r,d)) for r in M)
        tag,g = probe(E,n,K,log)
        if tag:
            return tag,tuple(x/s if tag>0 else x*s for x,s in zip(g,d))
        tag,h = probe(kernel(E,n),n,K,log)
        if tag:
            return -tag,tuple(x*s if tag>0 else x/s for x,s in zip(h,d))
        record = dict(n=n,trial=trial,d=d,g=g,h=h)
        log['pairs'].append(record)
        for side,raw in [(1,tuple(x/s for x,s in zip(g,d))),
                         (-1,tuple(x*s for x,s in zip(h,d)))]:
            for previous in history[side]:
                combined = two_rays(previous,raw)
                if combined is not None:
                    log['combined']+=1
                    return side,combined
            history[side].append(raw)
        if trial < limit:
            d = fixed_update(M,d,g,h)
            record['new_scale']=d
    return 0,None


def minor_equations(H,P,R):
    """Project P and require retired dual coordinates to be zero."""
    multipliers = kernel([tuple(r[i] for r in H) for i in P],len(H))
    cols = tuple(zip(*H))
    return tuple(tuple(dot(v,cols[i]) for i in R) for v in multipliers)


def lift(E,known,R,v,n):
    """Lift from a minor using only fixed original equations."""
    eq = [(*r,0) for r in E]
    eq.extend((*unit(j,n),-x) for j,x in zip(R,v,strict=True))
    eq.extend((*unit(j,n),0) for j in known)
    return affine_space(eq,n)[0]


def finish(layers,n):
    z = [F(0)]*n
    for g,S in reversed(layers):
        alpha = max([F(1)]+[(1-z[i])/g[i] for i in S])
        z = [x+alpha*y for x,y in zip(z,g)]
    assert min(z)>=0
    return tuple(z)


def anchor(H,t,K,log,fallback,retries):
    n = len(H[0])
    dual_eq = kernel(H,n)
    P,D,R = [],[],list(range(n))
    layers = []
    while t in R:
        M = minor_equations(H,P,R)
        # Retain a row basis before charging the smaller solver.
        M = bounded_chart(M,len(R)).rows
        tag,v = attempt(M,len(R),K,log,retries)
        if not tag:
            log['residuals'].append(len(R))
            if not fallback:
                return 'unresolved',None
            v = phase_one(M+(unit(R.index(t),len(R)),),(0,)*len(M)+(1,))
            if v is None:
                return 'no',None
            tag = 1
        assert min(v)>=0 and max(v)>0
        S = [j for j,x in zip(R,v) if x>0]
        if tag==1:
            g = lift(H,D,R,v,n)
            assert all(dot(r,g)==0 for r in H) and all(g[i]==0 for i in D)
            layers.append((g,S))
            P.extend(S)
        else:
            g = lift(dual_eq,P,R,v,n)
            assert all(dot(r,g)==0 for r in dual_eq) and all(g[i]==0 for i in P)
            D.extend(S)
        log['peels'].append((len(R),tag,len(S)))
        R = [i for i in R if i not in S]
    if t in D:
        return 'no',None
    z = finish(layers,n)
    assert z[t]>0 and all(dot(r,z)==0 for r in H)
    return 'yes',tuple(v/z[t] for v in z)


def solve(A,b,c,bits=12,fallback=True,retries=None):
    """Exact test entry for min c*x, A*x=b, x>=0. Use integers or Fraction."""
    if not __debug__ or bits<1:
        raise ValueError("assertions and positive precision required")
    A = tuple(tuple(map(F,r)) for r in A)
    b,c = tuple(map(F,b)),tuple(map(F,c))
    assert A and b and c and len(A)==len(b) and all(len(r)==len(c) for r in A)
    log = dict(combined=0,boxes=0,strict_dual=0,atom=0,pairs=[],peels=[],residuals=[])
    for status,E,rhs in certificate_systems(A,b,c):
        H = tuple((*r,-v) for r,v in zip(E,rhs))
        tag,z = anchor(H,len(E[0]),1<<bits,log,fallback,retries)
        if tag=='yes':
            return status,validate(A,b,c,status,z[:-1]),log
    if fallback:
        raise ArithmeticError("all three statuses rejected")
    return 'unresolved',None,log
