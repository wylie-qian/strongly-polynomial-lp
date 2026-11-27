"""Deterministic prices from frozen survivor pools via a unit winner-count oracle.

Both selectors receive a function count(p, S) on integer prices. Only the
finite test backend enumerates candidates. The ellipsoid uses rounded rational
central cuts; the dyadic driver implements projected approximate local search.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, isqrt, lcm
from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "research/stage19"))
from submodular_certificate import (
    anchored_direction, certify_or_descend, energy, greedy_base, market_oracle,
    pool_after_history,
)


def shift(price, mask, step):
    return tuple(x + (step if mask >> i & 1 else 0) for i, x in enumerate(price))


def clipped_move(price, mask, step, bound):
    sign, members = anchored_direction(mask, len(price))
    selected = set(members)
    return tuple(max(-bound, min(bound, x + sign*step)) if i in selected else x
                 for i, x in enumerate(price))


def partitions(step, cap):
    number = min(step, cap)
    for t in range(number):
        lo, hi = t*step//number, (t+1)*step//number
        yield lo, hi-lo


def scaled_value(count, price, step, cap):
    pieces = list(partitions(step, cap))

    @lru_cache(maxsize=None)
    def value(mask):
        return sum((length * count(shift(price, mask, start), mask)
                    for start, length in pieces), F(0)) / step
    return value


def threshold_minimize(value, n, phases, threshold):
    """A variable-precision Stage20 projected greedy run, with early stopping."""
    eta = F(1, 64*phases)
    gap = 4*eta
    point = (F(0),)*n
    total = [F(0)]*n
    best, best_value = 0, F(0)
    for iteration in range(1, 1024*n*phases**2+1):
        grad, chain = greedy_base(value, point)
        for mask, cost in chain:
            if cost < best_value:
                best, best_value = mask, cost
        total = [old+g for old, g in zip(total, grad)]
        lower = sum((min(F(0), v) for v in total), F(0)) / iteration
        if lower >= -threshold:
            return None
        if best_value < -threshold+gap:
            return best
        point = tuple(min(F(1), max(F(0), x-eta*g)) for x, g in zip(point, grad))
    raise AssertionError("projected gap theorem violated")


def dyadic_price(n, bound, count):
    if not isinstance(n, int) or n < 1 or not isinstance(bound, int) or bound < 0:
        raise ValueError("expected a positive dimension and nonnegative integer bid bound")
    price = (0,)*n
    if bound == 0:
        return price, 0, []
    phases = (8*bound-1).bit_length()
    assert 1 << phases >= 8*bound
    moves = []
    for j in range(1, phases+1):
        step = 1 << (phases-j)
        threshold = F(1, 4) + F(j, 4*phases)
        used = 0
        while True:
            value = scaled_value(count, price, step, 64*phases)
            mask = threshold_minimize(value, n, phases, threshold)
            if mask is None:
                break
            next_price = clipped_move(price, mask, step, bound)
            assert next_price != price
            price = next_price
            used += 1
            assert used <= 24*phases
        moves.append(used)
    return price, phases, moves


def simplex_oracle(point, count, bound=None):
    """Subgradient in anchored coordinates and the least-energy chain vertex."""
    base = (0, *(x.numerator//x.denominator for x in point))
    if bound is not None:
        # At the upper box boundary, choose the adjacent interior unit cell.
        base = (0, *(min(bound-1, x) for x in base[1:]))
    order = sorted(range(1, len(base)), key=lambda i: (base[i]-point[i-1], i))
    grad = [F(0)]*len(point)
    mask = 0
    previous = best_value = F(0)
    best = base
    for i in order:
        mask |= 1 << i
        current = count(base, mask)
        grad[i-1] = current-previous
        if current < best_value:
            best_value, best = current, shift(base, mask, 1)
        previous = current
    return tuple(grad), best


def primitive(vector):
    den = lcm(*(v.denominator for v in vector))
    numerators = [int(v*den) for v in vector]
    divisor = gcd(*numerators)
    assert divisor
    return [i//divisor for i in numerators]


def update_ellipsoid(center, matrix, normal, unit):
    """GLS (3.2.6)-(3.2.7), componentwise error less than one grid unit."""
    d = len(normal)
    assert d >= 2
    prod = [sum(x*y for x, y in zip(row, normal)) for row in matrix]
    norm = sum(x*y for x, y in zip(prod, normal))
    assert norm > 0
    denom = (d+1)**2 * norm
    # Computing floor(abs(v)*sqrt(unit/denom)) uses integer arithmetic.
    offset = [((v > 0)-(v < 0)) * isqrt(v*v*unit//denom) for v in prod]
    next_center = [c-delta for c, delta in zip(center, offset)]
    matrix_denom = 2*d*d*(d+1)*norm
    next_matrix = [[((2*d*d+3)*((d+1)*norm*x - 2*prod[i]*prod[j]))//matrix_denom
                    for j, x in enumerate(row)] for i, row in enumerate(matrix)]
    return next_center, next_matrix


def ellipsoid_price(n, bound, count):
    """An accepted integer price, with only O(n^4 log(n(2+bound))) unit count slots."""
    if not isinstance(n, int) or n < 1 or not isinstance(bound, int) or bound < 0:
        raise ValueError("expected a positive dimension and nonnegative integer bid bound")
    d = n-1
    if not d or bound == 0:
        return (0,)*n, 0
    outer = d*bound
    # Even at a corner, the protected box inside the legal cube has volume (1/8)^d.
    # The extra dyadic factor makes the final volume strictly smaller.
    limit = 5*d*(3*d+1+d*(2*outer).bit_length())+1
    precision = 8*limit
    unit = 1 << precision if d >= 2 else 1
    center = [0]*d
    matrix = [[outer**2*unit*int(i == j) for j in range(d)] for i in range(d)]
    lo, hi = F(-outer), F(outer)
    for iteration in range(1, limit+1):
        point = tuple(F(c, unit) for c in center) if d >= 2 else ((lo+hi)/2,)
        outside = next((i for i, x in enumerate(point) if abs(x) > bound), None)
        if outside is None:
            grad, trial = simplex_oracle(point, count, bound)
            verdict = certify_or_descend(lambda mask: count(trial, mask), n)
            if verdict["result"] == "certified":
                return trial, iteration
            direction = primitive(grad)
        else:
            direction = [0]*d
            direction[outside] = 1 if point[outside] > 0 else -1
        if d == 1:
            if direction[0] > 0:
                hi = point[0]
            else:
                lo = point[0]
        else:
            center, matrix = update_ellipsoid(center, matrix, direction, unit)
    raise AssertionError("ellipsoid exhausted the protected volume")


def test_oracle(plus, minus):
    @lru_cache(maxsize=None)
    def at(price):
        return market_oracle(plus, minus, price)[0]

    @lru_cache(maxsize=None)
    def count(price, mask):
        return at(price)(mask)
    return count


def check_calibrations():
    """Follow this selector from empty history with the Stage17 cofactor/label LP."""
    sys.path.insert(0, str(ROOT))
    from research.stage17.real_trace import ColdCalibration, label_lp

    traces = []
    bound = 16
    for ratio in (F(1, 256), F(32), F(-1, 2)):
        for select in (dyadic_price, ellipsoid_price):
            cal = ColdCalibration([[1, ratio]], [[-ratio, 1]], 2)
            history = []
            plus, minus = pool_after_history(2, bound+1, history)
            while plus and minus:
                pairs = len(plus)*len(minus)
                price = select(2, bound, test_oracle(plus, minus))[0]
                matrix, _ = cal.ask(price)
                labels = label_lp(matrix, 2, 1)
                history.append((price, labels))
                plus, minus = pool_after_history(2, bound+1, history)
                assert 16*len(plus)*len(minus) <= 9*pairs
            assert [p for p, _ in history] == cal.successful
            traces.append(history)
    assert all(trace[0][0] == (0, 0) for trace in traces)
    assert sum(len(trace) > 1 for trace in traces) >= 4
    return traces


def check():
    rng = Random(2107)
    markets = []
    integral = test_oracle([(0, 4)], [(0, -4)])
    unit = lambda p, s: int(integral(p, s))
    assert scaled_value(unit, (0, 0), 6, 16)(2) == F(-2, 6)
    for n in (2, 3, 4, 5):
        for k in range(2):
            initial = ((0,)*n, tuple(1 if i < 1+k else -1 for i in range(n)))
            plus, minus = pool_after_history(n, 2, [initial])
            if plus and minus:
                markets.append((n, 1, plus, minus))
    for n, bound in ((3, 21), (4, 25), (3, 213), (4, 2**12)):
        def word():
            return (0, *(None if rng.randrange(5) == 0 else rng.randint(-bound, bound)
                         for _ in range(n-1)))
        markets.append((n, bound, [word() for _ in range(7)], [word() for _ in range(9)]))
    for power in (4, 10, 40):
        h = 2**power
        markets.append((2, h, [(0, h)], [(0, -h)]))
    markets.extend(((1, 0, [(0,)], [(0,)]),
                    (3, 0, [(0, None, 0)], [(0, 0, None)]),
                    (3, 2**24, [(0, 2**24, None)], [(0, -2**24, None)])))

    checks = faces = right = coarse_steps = centers = 0
    for n, bound, plus, minus in markets:
        pairs = len(plus)*len(minus)
        count = test_oracle(plus, minus)
        for _ in range(6):
            p = (0, *(rng.randint(-bound, bound) for _ in range(n-1)))
            step = rng.choice((1, 3, 9, 65))
            cap = rng.choice((2, 6, 16))
            value = scaled_value(count, p, step, cap)
            amounts = [value(s) for s in range(1 << n)]
            for m, approx in enumerate(amounts):
                true = F(energy(plus, minus, shift(p, m, step)) - energy(plus, minus, p),
                         step*pairs)
                assert approx <= true <= approx + F(4, cap)
                k = rng.randrange(step)
                # Independent near-max descriptors at the unshifted price.
                def near(word, side):
                    scores = [(a-side*x, i) for i, (a, x) in enumerate(zip(word, p))
                              if a is not None]
                    peak = max(v for v, _ in scores)
                    return sum(1 << i for v, i in scores if v >= peak-k)
                inc = F(sum(bool(near(w, -1) & m) for w in minus), len(minus))
                loss = F(sum(near(w, 1) & ~m == 0 for w in plus), len(plus))
                assert inc-loss == count(shift(p,m,k),m)
                right += 1
                for v in range(1 << n):
                    assert approx+amounts[v] >= amounts[m & v]+amounts[m | v]
            point = tuple(F(x) + F(rng.randrange(8),8) for x in p[1:])
            grad, corner = simplex_oracle(point, count)
            z = (0, *point)
            ez = F(energy(plus, minus, z), pairs)
            assert F(energy(plus, minus, corner), pairs) <= ez
            for _ in range(6):
                q = (0, *(rng.randint(-bound, bound) for _ in point))
                assert F(energy(plus, minus, q), pairs) >= ez + sum(
                    g*(x-y) for g, x, y in zip(grad, q[1:], point))
                faces += 1
        # The two solvers receive only count(p, S), with no energy lookup.
        projected, phases, moves = dyadic_price(n, bound, count)
        def legal_count(p, mask):
            assert p[0] == 0 and all(-bound <= x <= bound for x in p)
            return count(p, mask)
        sepcut, cuts = ellipsoid_price(n, bound, legal_count)
        for p in (projected, sepcut):
            assert min(count(p, s) for s in range(1 << n)) >= F(-1, 2)
            wp, wm = market_oracle(plus, minus, p)[1:]
            for s in range(1 << n):
                survived = sum(a & ~s == 0 for a in wp)*sum(b & s == 0 for b in wm)
                assert 16*survived <= 9*pairs
                checks += 1
        if n == 2 and bound >= 16:
            assert projected[1] == sepcut[1] == bound
        centers += cuts
        coarse_steps += sum(moves)
        assert sum(moves) <= 24*phases**2
    traces = check_calibrations()
    return {"markets":len(markets), "feedback checks":checks, "near-max increments":right,
            "subgradient supports":faces, "dyadic strong moves":coarse_steps,
            "ellipsoid centers":centers, "calibrated LP traces":len(traces),
            "calibrated replies":sum(map(len,traces)), "actual histories":traces}


if __name__ == "__main__":
    print(check())
