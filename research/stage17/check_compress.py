"""Exact checks for online minor re-encoding and bounded-sign rounding."""

from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, floor
from random import Random


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def minus(x, y, factor):
    return tuple(a - factor * b for a, b in zip(x, y))


def nearest(x):
    return floor(x + F(1, 2))


def orthogonal(rows):
    stars = []
    mu = []
    for row in rows:
        v = tuple(map(F, row))
        coeffs = []
        for star in stars:
            a = dot(v, star) / dot(star, star)
            coeffs.append(a)
            v = minus(v, star, a)
        if not any(v):
            raise ValueError("dependent input")
        stars.append(v)
        mu.append(coeffs)
    return stars, mu


def lll(rows):
    """Small exact reference implementation with Lovasz parameter 3/4."""
    rows = list(rows)
    i = 1
    while i < len(rows):
        stars, mu = orthogonal(rows)
        for j in reversed(range(i)):
            a = nearest(mu[i][j])
            if a:
                rows[i] = minus(rows[i], rows[j], a)
                stars, mu = orthogonal(rows)
        if dot(stars[i], stars[i]) >= (F(3, 4) - mu[i][i-1]**2) * dot(stars[i-1], stars[i-1]):
            i += 1
        else:
            rows[i-1], rows[i] = rows[i], rows[i-1]
            i = max(1, i-1)
    return rows, orthogonal(rows)[0]


def one(i, n):
    return tuple(int(i == j) for j in range(n))


def residual(vector, stars):
    v = tuple(map(F, vector))
    for star in stars:
        v = minus(v, star, dot(v, star) / dot(star, star))
    return v


def determinant(a):
    if not a:
        return 1
    return sum((-1)**j * v * determinant([r[:j] + r[j+1:] for r in a[1:]])
               for j, v in enumerate(a[0]))


def orthogonal_kernel(rows, n):
    """Integral independent kernel vectors from one nonsingular minor."""
    if not rows:
        return [one(i, n) for i in range(n)]
    k = len(rows)
    for cols in combinations(range(n), k):
        square = [[r[j] for j in cols] for r in rows]
        det = determinant(square)
        if det:
            break
    else:
        raise ValueError("dependent constraints")
    kernel = []
    for j in range(n):
        if j in cols:
            continue
        v = [0] * n
        v[j] = det
        for i, pivot in enumerate(cols):
            replace = [r[:i] + [full[j]] + r[i+1:] for r, full in zip(square, rows)]
            v[pivot] = -determinant(replace)
        kernel.append(tuple(v))
    return kernel


def close_in_span(target, basis):
    if not basis:
        return (0,) * len(target)
    stars, _ = orthogonal(basis)
    r = tuple(target)
    for v, star in reversed(list(zip(basis, stars))):
        r = minus(r, v, nearest(dot(r, star) / dot(star, star)))
    return tuple(a-b for a, b in zip(target, r))


def sign_round(w, limit, stats=None):
    """Return shorter integer weights with all bounded homogeneous signs."""
    w = tuple(w)
    d = len(w)
    bound = 2**(d+3) * (d+1) * (limit+1)
    r0 = (4*d*(bound+1))**(d+2)
    growth = 32*d*limit*bound
    cap = (r0+1)*growth**d
    cap_bits = (cap-1).bit_length()+3
    while True:
        norm_squared = dot(w, w)
        bits = ((norm_squared-1).bit_length()+1)//2 if norm_squared else 0
        excess = bits-cap_bits
        if excess <= 8*(d+1):
            return w
        step_bits = excess//(2*(d+1))
        scale = 1 << step_bits
        span = []
        stars = []
        gram = F(1)
        while True:
            perp = residual(w, stars)
            parallel = minus(w, perp, 1)
            h = ceil(1+r0+sum(map(abs, parallel)))
            t = 4*scale*limit*h
            rows, gs = lll([tuple(t*x for x in one(i, d))+(w[i],) for i in range(d)])
            last = max((i for i, b in enumerate(gs) if dot(b, b) <= (2*limit*t)**2),
                       default=-1)
            candidate = None
            for row in rows[:last+1]:
                u = tuple(b//t for b in row[:-1])
                assert all(b % t == 0 for b in row[:-1])
                assert dot(u, u) <= bound**2 and abs(dot(u, w)) <= bound*t
                star = residual(u, stars)
                if any(star):
                    candidate = (u, star)
                    break
            if candidate is None:
                break
            u, star = candidate
            span.append(u)
            stars.append(star)
            gram *= dot(star, star)
            assert gram.denominator == 1 and gram >= 1
        assert h <= cap*scale**len(span)
        kernel = orthogonal_kernel(span, d)
        target = tuple(F(scale-1, scale)*x for x in perp)
        y = close_in_span(target, kernel)
        diff = minus(target, y, 1)
        assert dot(diff, diff) <= r0*r0
        new = tuple(int(x) for x in minus(w, y, 1))
        assert all(int(x) == x for x in y)
        assert 4*dot(new, new) <= dot(w, w)
        assert dot(new, new) <= 1 << (2*(bits-step_bits+1))
        if stats is not None:
            stats.append(len(span))
        w = new


class ShortAnswers:
    """Re-encode old grid answers using one fixed learned basis per epoch."""

    def __init__(self, basis, q, mtype, stats=None):
        self.old = tuple(map(F, basis))
        self.q = q
        m = len(basis)
        self.bound = 2**(2*m+8)*(m+1)
        limit = q*mtype*(1+2*(m+1)*self.bound)
        weights = tuple(int(q*x) for x in self.old) + (q,)
        assert all(a == q*b for a, b in zip(weights, self.old))
        compact = sign_round(weights, limit, stats)
        assert compact[-1] > 0
        self.new = tuple(F(x, compact[-1]) for x in compact[:-1])
        self.lattice = lll([one(i, m) + (log,) for i, log in enumerate(self.old)])[0]

    def answer(self, old_answer):
        m = len(self.old)
        target = (0,)*m + (F(old_answer),)
        closest = close_in_span(target, self.lattice)
        c, r = closest[:-1], F(old_answer) - closest[-1]
        if any(abs(v) > self.bound for v in (*c, r)):
            return None
        assert all(int(x) == x for x in c)
        assert r*self.q == int(r*self.q)
        assert dot(c, self.old)+r == old_answer
        return dot(c, self.new)+r


def sign(x):
    return (x > 0) - (x < 0)


def bounded_signs(w, v, norm):
    count = 0
    for a in product(range(-norm, norm+1), repeat=len(w)):
        if sum(map(abs, a)) <= norm:
            assert sign(dot(a, w)) == sign(dot(a, v))
            count += 1
    return count


def checks():
    rng = Random(1706)
    assert sign_round((0, 0, 0), 1) == (0, 0, 0)
    empty = ShortAnswers((), 8, 3)
    for old_answer in (F(-2), F(0), F(17, 8)):
        assert empty.answer(old_answer) == old_answer
    assert empty.answer(F(1 << 40)) is None
    stats = []
    forms = 0
    for n, exp in ((1, 120), (2, 210), (3, 280), (4, 430)):
        a = 1 << exp
        examples = [(a + rng.randrange(1000),) + tuple(rng.randint(-7, 7)*a +
                    rng.randint(-700, 700) for _ in range(n-1))]
        examples.append(tuple((-1)**i * (i+1)*a for i in range(n)))
        if n >= 2:
            examples.append(tuple((1 << (exp//(i+1))) for i in range(n)))
        for w in examples:
            v = sign_round(w, 3, stats)
            forms += bounded_signs(w, v, 3)
            assert max(abs(x).bit_length() for x in v) < max(abs(x).bit_length() for x in w)
    a = 1 << 480
    old = (F(3*a+1, 8), F(-a+2, 8))
    cstats = []
    engine = ShortAnswers(old, 8, 3, cstats)
    answers = set()
    for s in product((-1, 0, 1), repeat=len(old)):
        for grid in range(-16, 17):
            val = dot(s, old) + F(grid, 8)
            got = engine.answer(val)
            assert got is not None
            assert engine.answer(val) == got
            answers.add((val, got))
    # An independent representative is far from any bounded integer relation.
    assert engine.answer(F(1 << 180)) is None
    ans = sorted(answers)
    for _ in range(100):
        selection = rng.sample(ans, 3)
        before, after = zip(*selection)
        forms += bounded_signs((1, *before), (1, *after), 3)
    assert stats and cstats
    print(f"{forms} bounded forms; {len(answers)} short-relation answers; one new scale rejected")
    print(f"{len(stats)} weight reductions (protected ranks {sorted(set(stats))}); "
          f"online basis {max((abs(x.numerator)).bit_length() for x in old)} -> "
          f"{max(max(abs(x.numerator), x.denominator).bit_length() for x in engine.new)} bits")


if __name__ == "__main__":
    checks()
