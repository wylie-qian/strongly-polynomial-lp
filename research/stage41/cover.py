"""One proxy solve per status. Exact rational checks, including a golden root."""
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage36.labels import max_lp
from research.stage28.univariate import floor_scaled, dot, unit, empty, neg


def independent(M):
    """Deterministic rank profile and RREF."""
    rows = [list(r) for r in M]
    ids = list(range(len(rows)))
    piv = []
    for j in range(len(rows[0])):
        k = len(piv)
        i = next((i for i in range(k,len(rows)) if rows[i][j]),None)
        if i is None:
            continue
        rows[k],rows[i] = rows[i],rows[k]
        ids[k],ids[i] = ids[i],ids[k]
        rows[k] = [F(1)*x/rows[k][j] for x in rows[k]]
        for i in range(len(rows)):
            if i!=k:
                rows[i]=[a-rows[i][j]*b for a,b in zip(rows[i],rows[k])]
        piv.append(j)
    return ids[:len(piv)],piv,rows[:len(piv)]


def cover(D,g,K):
    """K is a power-of-two upper bound on nonzero minor magnitudes and inverses."""
    H = tuple((*r,-v) for r,v in zip(D,g,strict=True))
    d = len(H[0])
    n = 1<<(max(len(H),d)-1).bit_length()
    assert K>0 and K&(K-1)==0
    Z = n*K*K
    eps = F(1,64*n**4*K**6)
    scale = 2*n*Z*eps.denominator
    A,b = [],[]
    for r in H:
        assert max(map(abs,r))<=K
        row = tuple(F(floor_scaled(x,scale,K),scale) for x in r)+empty(d)
        A.extend((row,neg(row)))
        b.extend((eps/2,eps/2))
    for j in range(d):
        e = unit(j,d)
        A.extend((e+empty(d),empty(d)+e,neg(e)+e))
        b.extend((Z,1,0))
    point,_,steps = max_lp(A,b,empty(d)+(1,)*d)
    x = point[:d]
    S = tuple(j for j in range(d) if x[j] > F(1,2))
    assert all(abs(dot(r,x))<=eps for r in H)
    if d-1 not in S:
        return None,steps
    support = [[row[j] for j in S] for row in H]
    _,piv,rows = independent(support)
    w = [F(0)]*d
    for j in S:
        w[j] = x[j]
    for j,row in zip(piv,rows):
        w[S[j]] -= dot(row,[x[i] for i in S])
    assert all(dot(r,w)==0 for r in H)
    assert all(w[j]>F(1,2) for j in S)
    return tuple(v/w[-1] for v in w[:-1]),steps


def strip(D,g,z):
    """Keep this RHS and nonnegativity while deleting dependent columns."""
    assert min(z)>=0 and all(dot(row,z)==b for row,b in zip(D,g))
    z = list(z)
    while True:
        S = [j for j,v in enumerate(z) if v]
        _,piv,rows = independent([[r[j] for j in S] for r in D])
        free = next((j for j in range(len(S)) if j not in piv),None)
        if free is None:
            assert all(dot(row,z)==b for row,b in zip(D,g))
            return tuple(z)
        q = list(unit(free,len(S)))
        for i,row in zip(piv,rows):
            q[i] = -row[free]
        step = min(F(1)*z[j]/v for j,v in zip(S,q) if v>0)
        for j,v in zip(S,q):
            z[j] -= step*v
        assert min(z)>=0 and sum(bool(v) for v in z)<len(S)


def pieces_from_joint(status,z,groups,m,n):
    if status=='infeasible':
        yield z
    elif status=='unbounded':
        yield z[:n]
        yield z[n:]
    else:
        tau = z[2*n+2*m]
        for targets,v in zip(groups,(z[:n]+(tau,),z[n:2*n+2*m]+(tau,))):
            for j in (*targets,len(v)-1):
                yield tuple(F(1)*x/v[j] for x in v)


def trial_with_reuse(stats, K=None):
    from research.stage40.pencil import solve, check_trial

    def backend(D,g):
        stats["status_LPs"] += 1
        if K is None:
            return solve(D,g)
        z,steps = cover(D,g,K)
        stats["coverage_LPs"] += 1
        stats["Bland_pivots"] += steps
        return z

    def decompose(status,z,groups,m,n,tasks):
        for (D,g),seed in zip(tasks,pieces_from_joint(status,z,groups,m,n),strict=True):
            stats["avoided_LPs"] += 1
            v = strip(D,g,seed)
            stats["removed_columns"] += sum(bool(x) for x in seed)-sum(bool(x) for x in v)
            yield v

    def trial(A,w,P,u):
        stats["trials"] += 1
        return check_trial(A,w,P,u,backend,decompose)
    return trial
