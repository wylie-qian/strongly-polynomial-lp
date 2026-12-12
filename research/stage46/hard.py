"""Embedding the two folds into the *first* alternative of a standard LP."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage45.folding import glued, instance
from research.stage46.paired import F, kernel, dot, affine_space


def embed(k, delta, scale):
    assert delta > 0 and scale > 0
    H, n = glued(k, F(delta), split=True)
    W = kernel(H, n)
    A = tuple(tuple(scale*x for x in row[:-1]) for row in W)
    b = tuple(-scale*row[-1] for row in W)
    c = tuple(sum(col) for col in zip(*A))
    caps = tuple(F(i in (3*k+2, 3*k+3)) for i in range(n-1))
    assert tuple(dot(row, caps) for row in A) == b
    return A, b, c


def knots(k, delta):
    """Check the softened fixed-height KKT systems directly, over Q."""
    H, n, a, K = instance(k)
    H = H[:-1]
    # Variables x_0,...,x_k, then independent r's. Each S=1+l*x+b(h).
    q = len(K)+len(H)
    rows = []
    for j, row in enumerate(H):
        den = -row[len(K)+j]
        ell = tuple(v*w/den for v, w in zip(row, K))
        ell += tuple(-delta/den*int(i == j) for i in range(len(H)))
        rows.append((ell, row[-1]/den))
    weights = K+(1,)*len(H)
    gram = tuple(tuple(int(i == j)*weights[i]**2+sum(r[i]*r[j] for r,_ in rows)
                       for j in range(q)) for i in range(q))
    seen = set()
    for j in range(2**k):
        h = 1+F(2*j+1, a*2**(k+1))
        x = 1+a*(h-1)
        active = [0]
        for i in range(k):
            active.append(2*i+1+int(2*x < 3))
            x = 1+abs(2*x-3)+8*(h-1)
        assert tuple(active) not in seen
        seen.add(tuple(active))
        # grad f - sum mu_i*l_i = 0, S_i = 0 for i active
        E = [row+tuple(-rows[t][0][i] for t in active)+
             (sum(r[i]*b*h for r,b in rows),) for i, row in enumerate(gram)]
        E.extend(rows[t][0]+(0,)*len(active)+(1+rows[t][1]*h,) for t in active)
        sol, free = affine_space(E, q+len(active))
        assert not free and min(sol[q:]) > 0
        z = sol[:q]
        assert min(1+v*w for v,w in zip(z, weights)) > 0 and h < 2
        slack = tuple(1+dot(r,z)+b*h for r,b in rows)
        assert min(slack) == 0 and [i for i,s in enumerate(slack) if not s] == active
    return len(seen)
