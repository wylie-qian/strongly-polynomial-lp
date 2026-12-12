"""Finite rational instances for the two-block perturbation in obstruction.md."""
from itertools import combinations
from pathlib import Path
from random import Random
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage46.hard import glued, instance
from research.stage46.paired import F, kernel, dot, equations, flag
from research.stage46.fast import reflection, group_guard, pair_guard

BLOCK = ((4,-2,1,4,-2,4), (-1,-3,2,-3,1,-2), (-4,-2,0,2,-4,4))


def charts(B, n):
    H = kernel(B, n)
    a = kernel(H, n)
    b = kernel([w[::-1] for w in H], n)
    return a, tuple(w[::-1] for w in b)


def mixed(v):
    return min(v) < 0 < max(v)


def directions(k, delta):
    _, _, a, _ = instance(k)
    d = 5*k+5
    z = (0,)*(3*k+2)
    g = z+(-F(1,2),-F(1,2),-a/delta)+(-8/delta,)*(2*k)
    cap = z+(1,1)+(0,)*(2*k+1)
    return g+cap+(1,), (0,)*d+g+(1,)


def masked(k, delta, mu, eta, seed=4602):
    rng = Random(seed)
    M, n = glued(k, delta, split=True)
    W = kernel(M, n)
    d = n//2
    assert len(W) == d
    r, v = directions(k, delta)
    assert all(dot(row, r) == 0 for row in M)
    assert all(dot(row, v) == 0 for row in W)

    # Split each of the two supports between the ends. t stays last.
    first = set(range(d//2)) | {3*k+2, d+3*k+2, d+3*k+4}
    for i in range(n):
        if len(first) == d:
            break
        if i not in (3*k+3,d+3*k+3):
            first.add(i)
    order = sorted(first)+[j for j in range(n) if j not in first]
    def perm(x):
        return tuple(x[i] for i in order)
    def normal(x):
        y = tuple(rng.randint(-1000,1000) for _ in range(n-1))
        assert x[-1] == 1
        return y+(-dot(x[:-1], y),)
    def add(x, c, y):
        return tuple(a+c*b for a,b in zip(x,y,strict=True))
    # Drop a basis element where r has nonzero coefficient.
    basis = list(W)
    for i in range(d):
        test = basis[:i]+basis[i+1:]
        if len(kernel(test+[r], n)) == n-d:
            break
    C = [perm(r)]+[perm(add(row, mu, normal(v))) for row in test]
    U, V = perm(normal(r)), perm(normal(v))
    D = kernel(C, n)
    for rows, func in ((C,U),(D,V)):
        left, right = charts(rows, n)
        assert len(left) == len(right) == len(rows)
        for chart, flip in ((left,True),(right,False)):
            for row in chart:
                free = row[-len(rows):] if flip else row[:len(rows)]
                assert sum(bool(x) for x in free) == 1 and dot(row, func)
    def merge(x,y,z):
        return y[:3]+z[:3]+x[:-1]+y[3:]+z[3:]+x[-1:]
    b = (1,0,0,0,0,0)
    zero = (0,)*6
    T = [merge(w, add(zero,eta*dot(w,U),b), add(zero,-eta*dot(w,U),b)) for w in C]
    for w in BLOCK:
        T.append(merge(add((0,)*n, eta*w[0], V), w, zero))
        T.append(merge(add((0,)*n, -eta*w[0], V), zero, w))
    N = n+12
    L = kernel(T, N)
    assert len(L) == N-len(T)
    assert all(dot(w, merge(perm(r),zero,zero)) == 0 for w in L)
    assert all(dot(w, merge(perm(v),zero,zero)) == 0 for w in T)
    for rows in (T,L):
        assert all(mixed(w) for chart in charts(rows,N) for w in chart)
    return tuple(w[:-1] for w in L),tuple(-w[-1] for w in L),(0,)*(N-1)


def check(k):
    for ids in combinations(range(6), 3):
        assert not kernel([tuple(w[i] for i in ids) for w in BLOCK], 3)
    for rows in (BLOCK,kernel(BLOCK,6)):
        assert all(mixed(w) for chart in charts(rows,6) for w in chart)
    A,b,c = masked(k, F(1,2**24), F(1,2**40), F(1,2**90))
    M = tuple(row+(-x,) for row,x in zip(A,b))
    p = len(c)+1
    H = equations(M,c)
    assert flag(H,2*p) is None
    # At c=0 the other half is a disjoint block, so test the two guards on ker M.
    G,L = reflection(M,p)
    assert pair_guard(G,L,p-1) is group_guard(G,L,p-1) is None
    return dict(k=k, pairs=p, mixed_charts=4, pretests='miss')
