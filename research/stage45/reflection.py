"""Exact orthogonal-reflection continuation. No simplex or price oracle.
The number of chambers is an output-sensitive parameter. See README.md.
Run with Python 3.11+ and assertions enabled.
"""
from fractions import Fraction as F
from math import lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage28.univariate import certificate_systems, validate
from research.stage31.alternative import affine_space, dot, unit


def reflection(H, n):
    """Q = 2 projection(ker H) - I. Reference rational representation G/L."""
    W = affine_space([(*r,0) for r in H],n)[1]
    gram = tuple(tuple(dot(v,u) for u in W) for v in W)
    columns = tuple(zip(*W)) if W else ((),)*n
    rows = []
    for i,col in enumerate(columns):
        x,free = affine_space([(*r,-v) for r,v in zip(gram,col,strict=True)],len(W))
        assert not free
        rows.append(tuple(2*dot(x,w)-int(i==j) for j,w in enumerate(columns)))
    L = lcm(*(F(z).denominator for row in rows for z in row))
    G = tuple(tuple(int(L*z) for z in row) for row in rows)
    assert all(G[i][j]==G[j][i] and dot(G[i],G[j])==(i==j)*L*L
               for i in range(n) for j in range(n))
    return G,L


def lead(p,L):
    """Leading term of p((1-h)/L) as h -> 0+, including its sign."""
    # Multiply first by L^degree. Divide by (1-lambda) via partial sums.
    a = [v*L**(len(p)-1-i) for i,v in enumerate(p)]
    for k in range(len(p)):
        c = sum(a)
        if c:
            return k,F(c,L**(len(p)-1))
        for i in range(1,len(a)):
            a[i] += a[i-1]
        a.pop()
    return None, F(0)


def multiply(p,q):
    r = [0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        if a:
            for j,b in enumerate(q):
                r[i+j] += a*b
    return r


def adjugate(G,s):
    """det(I-x G D), adj(I-x G D) G, coefficient order ascending."""
    n = len(s)
    det, B = [1],[G]
    M = tuple(tuple(a*b for a,b in zip(r,s,strict=True)) for r in G)
    for k in range(1,n+1):
        prev = B[-1]
        c,rem = divmod(-sum(prev[i][i]*s[i] for i in range(n)),k)
        assert rem==0
        det.append(c)
        cols = tuple(zip(*prev))
        nxt = tuple(tuple(dot(r,col)+c*G[i][j] for j,col in enumerate(cols))
                    for i,r in enumerate(M))
        if k<n:
            B.append(nxt)
        else:
            assert all(not any(row) for row in nxt)
    return det,B


def chamber(G,L,s,t):
    """First facet ahead and the projected target in this chamber."""
    n = len(s)
    det,B = adjugate(G,s)
    v = [tuple(M[i][t] for M in B) for i in range(n)]
    orders = [lead(row,L) for row in v]
    k,c = lead(det,L)
    assert c>0 and all(j is None or j>=k-1 for j,_ in orders)
    # z=e_t+lambda D Q z, Qz=B e_t / (L det).
    w = tuple(s[i]*a/(L*c) if j==k-1 else F(0) for i,(j,a) in enumerate(orders))
    assert dot(w,w)==w[t]
    assert all(dot(row,w)==L*sgn*b for row,sgn,b in zip(G,s,w,strict=True))
    # y=Qz starts at g_i=1+zeta^(i+1).  A=det I + x B (D-I).
    def intercept(i,j):
        if j==-1:
            return [det[0]]+[det[h+1]+sum(M[i][a]*(s[a]-1) for a in range(n))
                              for h,M in enumerate(B)]
        return [int(i==j)]+[det[h+1]*int(i==j)+M[i][j]*(s[j]-1)
                             for h,M in enumerate(B)]

    def earlier(i,j):
        # Compare -A_i g / v_i and -A_j g / v_j. Both direction signs
        # are nonzero. First compare the constant, then the zeta powers.
        for a in range(-1,n):
            p = multiply(intercept(j,a),v[i])
            q = multiply(intercept(i,a),v[j])
            _,b = lead([x-y for x,y in zip(p,q,strict=True)],L)
            if b:
                return b*s[i]*s[j] < 0
        raise ArithmeticError('independent rows cannot tie identically')

    first = None
    for i,(_,a) in enumerate(orders):
        if s[i]*a<0 and (first is None or earlier(i,first)):
            first=i
    return first,w


def pair_guard(G,L,t):
    """Look for an eigenvector e_t + r*e_j with r>=0 in either eigenspace."""
    n = len(G)
    for tag in (1,-1):
        def col(j):
            return tuple(row[j]-tag*L*(i==j) for i,row in enumerate(G))
        a = col(t)
        if not any(a):
            return tag,tuple(map(F,unit(t,n)))
        for j in range(n):
            if j==t:
                continue
            b = col(j)
            i = next((i for i,z in enumerate(b) if z),None)
            if i is None:
                continue
            r = F(-a[i],b[i])
            if r>0 and all(x+r*y==0 for x,y in zip(a,b)):
                return tag,tuple(F(i==t)+r*(i==j) for i in range(n))
    return None


def group_guard(G,L,t):
    """Test nonnegative rays on at most two classes of proportional coordinates."""
    n=len(G)
    for tag in (1,-1):
        groups={}
        for i,row in enumerate(G):
            v=tuple(x+tag*L*(i==j) for j,x in enumerate(row))
            a=next((abs(x) for x in v if x),0)
            if a:
                key=tuple(F(x,a) for x in v)
                groups.setdefault(key,{})[i]=a
        first=next((g for g in groups.values() if t in g),None)
        if first is None:
            continue
        def vector(g):
            return tuple(F(g.get(i,0)) for i in range(n))
        def residual(x):
            return tuple(dot(row,x)-tag*L*u for row,u in zip(G,x))
        x=vector(first)
        a=residual(x)
        if not any(a):
            return tag,tuple(z/x[t] for z in x)
        for g in groups.values():
            if t in g:
                continue
            y=vector(g)
            b=residual(y)
            i=next((i for i,z in enumerate(b) if z),None)
            if i is None:
                continue
            r=-a[i]/b[i]
            if r>0 and all(u+r*v==0 for u,v in zip(a,b)):
                return tag,tuple((u+r*v)/x[t] for u,v in zip(x,y))
    return None


def anchor(H,n,t,budget=None,early=True,paired=True,guard=True):
    """Find the side of t. None means budget exhaustion only."""
    G,L = reflection(H,n)
    if guard:
        proof = pair_guard(G,L,t) or group_guard(G,L,t)
        if proof is not None:
            return *proof,0
    # The second path uses -Q. Convert the winning sign back to Q.
    paths = [(G,1,[1]*n)]
    if paired:
        paths.append((tuple(tuple(-a for a in row) for row in G),-1,[1]*n))
    visits = 0
    while budget is None or visits<budget:
        M,orientation,s = paths[visits % len(paths)]
        j,w = chamber(M,L,s,t)
        visits += 1
        if j is None or (early and w[t]>0 and min(w)>=0):
            assert min(w)>=0 and w[t]>0
            g = tuple(x/w[t] if a==s[t] else F(0) for a,x in zip(s,w,strict=True))
            tag = orientation*s[t]
            assert g[t]==1 and min(g)>=0
            assert all(dot(r,g)==L*tag*v for r,v in zip(G,g,strict=True))
            if tag>0:
                assert all(dot(r,g)==0 for r in H)
            else:
                assert all(dot(r,g)==0 for r in affine_space([(*r,0) for r in H],n)[1])
            return tag,g,visits
        s[j] *= -1
    return None,None,visits


def solve(A,b,c,budget=None,early=True,paired=True,guard=True):
    """min c*x subject to Ax=b, x>=0. Exact for integer or Fraction inputs.
    A budget is shared by all status systems. 'unresolved' has no LP meaning.
    """
    if not __debug__:
        raise RuntimeError('run without -O')
    A = tuple(tuple(map(F,r)) for r in A)
    b,c = tuple(map(F,b)),tuple(map(F,c))
    assert A and c and len(A)==len(b) and all(len(r)==len(c) for r in A)
    log = []
    for status,E,rhs in certificate_systems(A,b,c):
        H = tuple((*r,-v) for r,v in zip(E,rhs,strict=True))
        n = len(H[0])
        tag,g,visits = anchor(H,n,n-1,budget,early,paired,guard)
        log.append((status,n,visits,tag))
        if tag is None:
            return 'unresolved',None,log
        if tag>0:
            return status,validate(A,b,c,status,g[:-1]),log
        if budget is not None:
            budget -= visits
    raise ArithmeticError('all certificate systems rejected')
