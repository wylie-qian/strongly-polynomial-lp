"""Dimension-only guards and exact pencil detection. See README for bit model.
The small-instance solver inside search still uses Phase I for its LP calls.
"""
from fractions import Fraction as F
if __package__:
    from .pencil import pencil, floor_scaled, search
else:
    from pencil import pencil, floor_scaled, search


def detect(A):
    """Recover S+tT when S,T integral of magnitude <= N. No bit access to A."""
    n = len(A)+len(A[0])+2
    base = next((x for row in A for x in row if x not in range(-n,n+1)),None)
    def candidates():
        if base is None:
            yield F(0)
        else:
            for a in range(-n,n+1):
                for b in range(1,n+1):
                    yield (base-a)*F(1,b)
    for t in candidates():
        lookup = sorted((a+t*b,a,b) for a in range(-n,n+1) for b in range(-n,n+1))
        def find(x):
            l,r = 0,len(lookup)
            while l<r:
                i = (l+r)//2
                if lookup[i][0]<x:
                    l = i+1
                else:
                    r = i
            return lookup[l][1:] if l<len(lookup) and lookup[l][0]==x else None
        entries = [[find(x) for x in row] for row in A]
        if all(v is not None for row in entries for v in row):
            S,T = (tuple(tuple(v[j] for v in row) for row in entries) for j in (0,1))
            assert pencil(S,T,t)==tuple(map(tuple,A))
            return S,T,t
    return None


def bounds(n):
    k = 8*n
    D = k*k
    h = 8*D*((2*k).bit_length()+(2*n+1).bit_length()+2)
    sep = 8*(D+1)*(h+(2*D+2).bit_length()+1)
    L = sep+h+5
    return h,D,L,h+D*(L+h+5)+5,4*(D+1)*(h+3)


def solve_pencil(S,T,t,b,c,*,trial_factory=None):
    n = len(b)+len(c)+2
    assert all(type(x) is int and abs(x)<=n for M in (S,T) for row in M for x in row)
    t = F(t) if type(t) is int else t
    A = pencil(S,T,t)
    w = tuple(b)+tuple(c)
    def run(P,p,limit,root_data=None):
        opts = dict(trial=trial_factory(root_data)) if trial_factory else {}
        return search(A,w,P,p,limit,**opts)[0]
    # Cheap certificate-only probes. An unsuccessful probe has no logical
    # effect on the subsequent root test. Always check on A, b and c.
    q = 1<<16
    j = floor_scaled(max(F(-32),min(F(32),t)),q,32)
    for r in (j,j+1):
        result = run(pencil(S,T,F(r,q)),64,12*n)
        if result:
            return result
    h,D,L,endpoint,root = bounds(n)
    def attempt(s,B):
        p = 12*(B+n.bit_length()+4)
        data = (D,h,p) if B==root else None
        return run(pencil(S,T,s),p,10*n*n*(p+n.bit_length()+4),data)
    U = 1<<(h+2)
    if abs(t)>=U:
        result = attempt(F(U if t>0 else -U),endpoint)
    else:
        q = 1<<L
        j = floor_scaled(t,q,U)
        result = attempt(F(j-1,q),endpoint) or attempt(F(j+1,q),endpoint)
        if not result:
            result = attempt(t,root)
    if not result:
        raise ArithmeticError("the pencil guard failed")
    return result
