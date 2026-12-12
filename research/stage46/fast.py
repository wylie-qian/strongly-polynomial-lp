"""Certified one-discount implementation of Stage 45 for integer G,L.
Only the zeta perturbation remains lexicographic. One rank-one change per wall.
"""
from math import lcm
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage45.reflection import F, affine_space, dot, pair_guard, group_guard


def reflection(H, n):
    """One Gauss-Jordan solve for all columns of the projector."""
    W = affine_space([(*r, 0) for r in H], n)[1]
    k = len(W)
    C = tuple(zip(*W)) if k else ((),)*n
    T = [tuple(dot(u, v) for v in W)+u for u in W]
    for j in range(k):
        # Every leading principal block of the Gram matrix is positive definite.
        T[j] = tuple(x/T[j][j] for x in T[j])
        for i in range(k):
            if i != j and T[i][j]:
                a = T[i][j]
                T[i] = tuple(x-a*y for x, y in zip(T[i], T[j]))
    Y = tuple(zip(*(row[k:] for row in T))) if k else ((),)*n
    Q = tuple(tuple(2*dot(u, v)-int(i == j) for j, v in enumerate(Y))
              for i, u in enumerate(C))
    L = lcm(*(F(v).denominator for row in Q for v in row))
    G = tuple(tuple(int(L*v) for v in row) for row in Q)
    assert all(G[i][j] == G[j][i] and dot(G[i], G[j]) == (i == j)*L**2
               for i in range(n) for j in range(n))
    return G, L


def exact_div(a, b):
    q, r = divmod(a, b)
    assert r == 0
    return q


def projection(G, L, s, t):
    n = len(s)
    E = [tuple(a-L*s[i]*(i == j) for j, a in enumerate(row))+(0,)
         for i, row in enumerate(G)]
    V = affine_space(E, n)[1]
    gram = [tuple(dot(u, v) for u in V)+(-v[t],) for v in V]
    w, free = affine_space(gram, len(V))
    assert not free
    return tuple(dot(w, col) for col in zip(*V)) if V else (F(0),)*n


class Path:
    """C is adj(K), d is det(K), K = J G - (J-1)L diag(s)."""
    def __init__(self, G, L, t):
        n = len(G)
        self.G, self.L, self.t, self.s = G, L, t, [1]*n
        self.bound = (4*n*L)**n
        self.J = J = 16*n*self.bound**2
        self.a = a = (J-1)*L
        neg = exact_div(n*L-sum(G[i][i] for i in range(n)), 2*L)
        self.d = d = L**n*(1-2*J)**neg
        self.C = tuple(tuple(exact_div((J*x+a*(i == j))*d, L*L*(2*J-1))
                             for j, x in enumerate(row)) for i, row in enumerate(G))

    def flip(self, j):
        C, a = self.C, 2*self.a*self.s[j]
        d = self.d+a*C[j][j]
        assert d
        self.C = tuple(tuple(exact_div(d*x-a*row[j]*y, self.d)
                             for x, y in zip(row, C[j])) for row in C)
        self.s[j] *= -1
        self.d = d

    def read(self):
        C, d, s = self.C, self.d, self.s
        n = len(s)
        direction = C[self.t]
        def intercept(i):
            coeff = tuple(d*(i == j)+self.a*x*(s[j]-1) for j, x in enumerate(C[i]))
            return (sum(coeff),)+coeff
        def earlier(i,j):
            for a, b in zip(intercept(i), intercept(j)):
                v = b*direction[i]-a*direction[j]
                if v:
                    return v*s[i]*s[j] < 0
            raise ArithmeticError('independent intercepts')
        first = None
        signs = []
        orientation = 1 if d > 0 else -1
        for i, x in enumerate(direction):
            slope = s[i]*orientation*x
            if slope < 0 and (first is None or earlier(i, first)):
                first = i
            v = 2*self.bound*self.L*slope
            signs.append(int(v > abs(d))-int(v < -abs(d)))
        return first, tuple(signs)


def anchor(H, n, t, budget=None, guard=True):
    G, L = reflection(H, n)
    if guard:
        proof = pair_guard(G, L, t) or group_guard(G, L, t)
        if proof is not None:
            return *proof, 0
    if budget == 0:
        return None, None, 0
    paths = (Path(G, L, t), Path(tuple(tuple(-a for a in row) for row in G), L, t))
    visits = 0
    while budget is None or visits < budget:
        k = visits % 2
        path = paths[k]
        j, signs = path.read()
        visits += 1
        if j is None or (signs[t] > 0 and min(signs) >= 0):
            w = projection(path.G, L, path.s, t)
            assert tuple((a > 0)-(a < 0) for a in w) == signs
            assert w[t] > 0 and min(w) >= 0
            g = tuple(a/w[t] if b == path.s[t] else F(0) for a, b in zip(w, path.s))
            tag = (1-2*k)*path.s[t]
            assert g[t] == 1 and min(g) >= 0
            assert all(dot(row, g) == tag*L*a for row, a in zip(G, g))
            return tag, g, visits
        path.flip(j)
    return None, None, visits
