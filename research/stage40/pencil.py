"""Lazy sign cuts on a matrix pencil. Exact small-instance reference.
The included Phase I uses Bland pivots, not the Vaidya complexity backend.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage28.univariate import (Golden, sign, dot, unit, empty, neg,
    certificate_systems, validate, reconstruct, floor_scaled)


def pencil(S, T, t):
    return tuple(tuple(F(a) + t * b for a, b in zip(row, slope, strict=True))
                 for row, slope in zip(S, T, strict=True))


def det(rows):
    w = [list(r) for r in rows]
    v = F(1)
    for j in range(len(w)):
        i = next((i for i in range(j, len(w)) if w[i][j]), None)
        if i is None:
            return F(0)
        if i != j:
            w[i], w[j] = w[j], w[i]
            v = -v
        v *= w[j][j]
        for i in range(j+1, len(w)):
            x = F(1)*w[i][j]/w[j][j]
            w[i] = [a-x*b for a,b in zip(w[i], w[j])]
    return v


def solve(D, g):
    """Nonnegative equalities. Exact Phase I with artificial identity."""
    m,n = len(g), len(D[0])
    B = list(range(n,n+m))
    tab = [[F(1)*x for x in (*(row if b>=0 else neg(row)),*unit(i,m),abs(b))]
           for i,(row,b) in enumerate(zip(D,g))]
    while True:
        j = next((j for j in range(n+m) if j not in B and
                  sum(row[j] for row,k in zip(tab,B) if k>=n) > int(j>=n)), None)
        if j is None:
            if any(k>=n and row[-1] for row,k in zip(tab,B)):
                return None
            z = [F(0)]*n
            for k,row in zip(B,tab):
                if k<n:
                    z[k] = row[-1]
            assert min(z)>=0 and all(dot(r,z)==b for r,b in zip(D,g))
            return tuple(z)
        i = min((i for i,row in enumerate(tab) if row[j]>0),
                key=lambda i: (tab[i][-1]/tab[i][j],B[i]))
        B[i] = j
        tab[i] = [x/tab[i][j] for x in tab[i]]
        for k in range(m):
            if k != i and tab[k][j]:
                tab[k] = [x-tab[k][j]*y for x,y in zip(tab[k],tab[i])]


def tasks(A, w, status, groups=()):
    m,n = len(A),len(A[0])
    b,c = w[:m],w[m:]
    if status == 'infeasible':
        yield next(certificate_systems(A,b,c))[1:]
    elif status == 'unbounded':
        yield A,b
        yield (*A,c),(*empty(m),-1)
    else:
        for side,targets in enumerate(groups):
            if side == 0:
                E = tuple((*row,-v) for row,v in zip(A,b))
                keep = set(targets)
            else:
                E = tuple((*col,*neg(col),*unit(i,n),-c[i]) for i,col in enumerate(zip(*A)))
                keep = set(range(2*m))|set(targets)
            last = len(E[0])-1
            E = tuple(tuple(x if j in keep or j==last else 0 for j,x in enumerate(row)) for row in E)
            for j in (*targets,last):
                yield (*E,unit(j,last+1)), (*empty(len(E)),1)


def answer(A,w,status,groups,pieces):
    m,n = len(A),len(A[0])
    if status == 'infeasible':
        z = pieces[0]
    elif status == 'unbounded':
        z = pieces[0]+pieces[1]
    else:
        k = len(groups[0])+1
        def combine(vs):
            v = tuple(map(sum, zip(*vs)))
            assert v[-1] > 0
            return tuple(x/v[-1] for x in v[:-1])
        x,dual = combine(pieces[:k]),combine(pieces[k:])
        scale = max([F(1)]+[F(1)/(u+v) for u,v in zip(x,dual[2*m:])])
        z = tuple(scale*y for y in x+dual)+(scale,)
    return validate(A,w[:m],w[m:],status,z)


def check_trial(A,w,P,u,backend=solve,decompose=None):
    """Use a proxy certificate. Inspect only basis, numerator and consistency minors."""
    m,n = len(A),len(A[0])
    groups = ()
    for status,D,g in certificate_systems(P,u[:m],u[m:]):
        z = backend(D,g)
        if z is not None:
            break
    else:
        raise ArithmeticError('no proxy status')
    if status == 'optimal':
        groups = (tuple(j for j in range(n) if z[j]),
                  tuple(2*m+j for j in range(n) if z[n+2*m+j]))
    old = list(tasks(A,w,status,groups))
    new = list(tasks(P,u,status,groups))
    pieces = []
    seeds = decompose(status,z,groups,m,n,new) if decompose else None
    for k,(D,g) in enumerate(new):
        z = next(seeds) if seeds is not None else solve(D,g)
        assert z is not None
        J = tuple(i for i,x in enumerate(z) if x)
        _,I = reconstruct(D,g,J)
        def value(M,v,R,C):
            E,h = list(tasks(M,v,status,groups))[k]
            return det([[(E[i][j] if j>=0 else h[i]) for j in C] for i in R])
        tests = [(I,J)]+[(I,J[:j]+(-1,)+J[j+1:]) for j in range(len(J))]
        tests += [((*I,i),(*J,-1)) for i in range(len(D)) if i not in I]
        for R,C in tests:
            x,y = value(A,w,R,C),value(P,u,R,C)
            if sign(x)==sign(y):
                continue
            zero = empty(m+n)
            # Every test is constant or homogeneous linear. A changed constant
            # or vanished necessary normal invalidates this proxy.
            if value(P,zero,R,C) or value(A,zero,R,C):
                return 'reject',None
            a = tuple(value(P,unit(j,m+n),R,C) for j in range(m+n))
            assert dot(a,u)==y
            return ('zero',a) if not x else ('cut',tuple(sign(x)*v for v in a))
        pieces.append(reconstruct(*old[k],J,I)[0])
    return 'ok',(status,answer(A,w,status,groups,pieces))


def chart(rows,d):
    """RREF nullspace. Free coordinates are unchanged."""
    r = [list(row) for row in rows]
    piv = []
    for j in range(d):
        k = len(piv)
        i = next((i for i in range(k,len(r)) if r[i][j]),None)
        if i is None:
            continue
        r[k],r[i] = r[i],r[k]
        r[k] = [F(1)*x/r[k][j] for x in r[k]]
        for i in range(len(r)):
            if i != k:
                r[i] = [x-r[i][j]*y for x,y in zip(r[i],r[k])]
        piv.append(j)
    assert len(piv)==len(rows)
    return tuple(tuple(-r[piv.index(i)][j] if i in piv else F(i==j)
                       for i in range(d)) for j in range(d) if j not in piv)


def grid(x, bits):
    return F((x.numerator << bits)//x.denominator,1 << bits)


def update(c,Q,a,bits):
    """Rounded central ellipsoid cut a.(x-c)>=0, dimension >= 2."""
    d = len(c)
    v = tuple(dot(r,a) for r in Q)
    h = dot(a,v)
    assert h>0 and d>=2
    # Compute coordinate shifts to absolute error < 2^-bits by integer sqrt.
    def shift(x):
        z = x*x/h/(d+1)**2
        return sign(x)*F(isqrt((z.numerator << (2*bits))//z.denominator),1<<bits)
    u = tuple(x+shift(y) for x,y in zip(c,v))
    gamma = F(1,100*d*d)
    inflate = (1+gamma)**2
    raw = tuple(tuple(F(d*d,d*d-1)*(z-F(2,d+1)*x*y/h)
                      for z,y in zip(row,v)) for row,x in zip(Q,v))
    B = tuple(tuple(grid(inflate*z,bits)+F(d*(i==j),1<<bits)
                    for j,z in enumerate(row)) for i,row in enumerate(raw))
    return u,B


def search(A,w,P,precision,limit,audit=False,trial=check_trial):
    """One candidate parameter. Limits are finite fixture budgets in test mode.
    Use the proved guard and volume budget in README for the theoretical search.
    """
    zeros,trace = [],[]
    d = len(w)
    scale = 1<<precision
    while True:
        U = chart(zeros,d)
        k = max(2,len(U))
        c = (F(0),)*k
        Q = tuple(tuple(F(k*(i==j)) for j in range(k)) for i in range(k))
        for step in range(limit):
            bad = next((i for i,y in enumerate(c) if abs(y)>1),None)
            if bad is not None:
                tag = 'box'
                a = tuple(-sign(c[bad])*F(j==bad) for j in range(k))
            else:
                y = tuple(grid(x,precision) for x in c)
                u = tuple(sum((y[j]*v[i] for j,v in enumerate(U)),F(0)) for i in range(d))
                tag,row = trial(A,w,P,u)
                if tag in ('ok','reject'):
                    return row,trace+[tag]
                if tag=='zero':
                    assert dot(row,u)
                    zeros.append(row)
                    trace.append(tag)
                    break
                a = tuple(dot(row,v) for v in U)+empty(k-len(U))
                assert dot(a,y)<=0
                h = max(map(abs,a))
                if not h:
                    return None,trace+['lost']
                a = tuple(F(floor_scaled(x/h,scale,1),scale) for x in a)
            trace.append(tag)
            c,B = update(c,Q,a,10*(step+k+2))
            if audit:
                assert 0 < det(B) < det(Q)
            Q = B
        else:
            return None,trace+['budget']
