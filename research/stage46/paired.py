"""Exact self-dual LP reduction with lexicographic elimination on paired minors."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage45.reflection import F, affine_space, dot, unit, validate
from research.stage46.fast import anchor


def kernel(H, width):
    return affine_space([(*row, 0) for row in H], width)[1]


def equations(M, c):
    """z=(x,t) in ker M, d=(s,r) in (tc,-cx)+row(M)."""
    p = len(c)+1
    return tuple(row+(0,)*p for row in M) + tuple(
        tuple(v[-1]*a for a in c)+(-dot(v[:-1], c),)+v for v in kernel(M, p))


def swap(v):
    k = len(v)//2
    return v[k:]+v[:k]


def pack(sequence):
    """Each coordinate's first nonzero entry must be positive."""
    size = [abs(a) for row in sequence for a in row if a]
    ratio = 1+F(max(size), min(size))
    z = (F(0),)*len(sequence[0])
    for row in sequence:
        z = tuple(ratio*x+y for x, y in zip(z, row, strict=True))
    assert min(z) >= 0
    return z


def flag(H, width):
    """Find a chain of oriented kernel rows, allowing negatives on covered columns."""
    seen, seq = set(), []
    for reverse in (True, False):
        def order(row):
            return row[::-1] if reverse else row
        basis = kernel(tuple(order(r) for r in H), width)
        moves = []
        for v in basis:
            u = order(v)
            pos = {j for j, a in enumerate(u) if a > 0}
            neg = {j for j, a in enumerate(u) if a < 0}
            moves.extend(((u, pos, neg), (tuple(-a for a in u), neg, pos)))
        while True:
            before = len(seen)
            for v, pos, neg in moves:
                if neg <= seen and not pos <= seen:
                    seen.update(pos)
                    seq.append(v)
            if len(seen) == before:
                break
        if len(seen) == width//2:
            break
    return pack(seq) if seq else None


def restrict(H, P, R):
    """Project away P. Their mates have already been set to zero."""
    if not P:
        return H
    cols = tuple(zip(*H))
    L = kernel([cols[j] for j in P], len(H))
    return tuple(tuple(dot(u, cols[j]) for j in R) for u in L)


def lift(H, Z, R, v, width):
    eq = [(*row, 0) for row in H]+[(*unit(j, width), 0) for j in Z]
    eq.extend((*unit(j, width), -a) for j, a in zip(R, v, strict=True))
    return affine_space(eq, width)[0]


def completion_system(B, k):
    # Every unresolved pair must have at least one unit of mass.
    E = [r+(0,)*k for r in B]
    E.extend(unit(j,k)*2+tuple(-x for x in unit(j,k)) for j in range(k))
    return tuple(E), (0,)*len(B)+(1,)*k


def cover(H, p, budget, complete, log):
    P, Z, layers = [], [], []
    while len(P) < p:
        live = tuple(i for i in range(p) if i not in P and i not in Z)
        R = live+tuple(i+p for i in live)
        k = len(live)
        B = restrict(H, P, R)
        v = flag(B, 2*k)
        method = 'flag'
        if v is None:
            tag, u, visits = anchor(B, 2*k, k-1, budget)
            log['visits'] += visits
            if budget is not None:
                budget -= visits
            if tag is None:
                log['residuals'].append(k)
                if complete is None:
                    return None
                E, b = completion_system(B, k)
                w = complete(E, b)
                assert w is not None and len(w) == 3*k and min(w) >= 0
                assert tuple(dot(r, w) for r in E) == b
                v, method = w[:2*k], 'completion'
            else:
                v, method = (u if tag > 0 else swap(u)), 'anchor'
        assert min(v) >= 0 and all(dot(row, v) == 0 for row in B)
        assert dot(v, swap(v)) == 0
        layers.append(lift(H, Z, R, v, 2*p))
        new = [j for j, x in zip(R, v, strict=True) if x > 0]
        assert new
        P.extend(new)
        Z.extend((j+p) % (2*p) for j in new)
        log['steps'].append((k, method, len(new)))
    u = pack(layers)
    assert all(dot(r, u) == 0 for r in H)
    assert all(a*b == 0 and a+b > 0 for a, b in zip(u, swap(u)))
    return u


def solve(A, b, c, budget=None, complete=None):
    """Minimize c*x with A*x=b, x>=0. Optional complete(E,rhs) solves E*w=rhs,w>=0.
    A finite shared chamber budget with no backend may give 'unresolved'.
    """
    if not __debug__:
        raise RuntimeError('run without -O')
    A = tuple(tuple(map(F, row)) for row in A)
    b, c = tuple(map(F, b)), tuple(map(F, c))
    assert A and c and len(A) == len(b) and all(len(row) == len(c) for row in A)
    assert budget is None or budget >= 0
    log = dict(visits=0, residuals=[], steps=[], systems=0)
    M = tuple((*row, -a) for row, a in zip(A, b, strict=True))
    p = len(c)+1

    def run(cost):
        log['systems'] += 1
        left = None if budget is None else budget-log['visits']
        u = cover(equations(M, cost), p, left, complete, log)
        if u is None:
            return None
        x, t, s, r = u[:p-1], u[p-1], u[p:-1], u[-1]
        d = tuple(a-t*q for a, q in zip(s, cost))+(r+dot(cost, x),)
        y = affine_space([(*row, -a) for row, a in zip(zip(*M), d, strict=True)], len(b))[0]
        assert r == -dot(cost, x)-dot(b, y)
        return x, t, s, y

    def signed(y):
        return tuple(max(a, 0) for a in y)+tuple(max(-a, 0) for a in y)

    def infeasible(y):
        z = signed(tuple(a/(-dot(b, y)) for a in y))
        return 'infeasible', validate(A, b, c, 'infeasible', z), log

    ans = run(c)
    if ans is None:
        return 'unresolved', None, log
    x, t, s, y = ans
    if t > 0:
        scale = max(F(1), 1/t, *(1/(a+d) for a, d in zip(x, s)))
        z = tuple(scale*a for a in x+signed(tuple(-v for v in y))+s+(t,))
        return 'optimal', validate(A, b, c, 'optimal', z), log
    if dot(b, y) < 0:
        return infeasible(y)
    assert dot(c, x) < 0
    ans = run((F(0),)*len(c))
    if ans is None:
        return 'unresolved', None, log
    v, h, _, y = ans
    if not h:
        return infeasible(y)
    z = tuple(a/h for a in v)+tuple(a/(-dot(c, x)) for a in x)
    return 'unbounded', validate(A, b, c, 'unbounded', z), log
