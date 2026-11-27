"""Static exact aggregate of clipped two-dimensional difference-constraint cells.

Compile every summand to affine tests and polynomial coefficients, and index
the tests by ordinary orthogonal dominance. This is an independent 2-D
specialization of the fixed-dimensional fiber-sum construction. All trial
boxes have six integer parameters, including both bounds on y-x.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb
from random import Random


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def scalar(c):
    # An affine parameter form has one constant and six variable coefficients.
    return (c, 0, 0, 0, 0, 0, 0)


P = tuple((0, *(int(i == j) for i in range(6))) for j in range(6))
ZERO = (0,) * 10


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def fold(records):
    return tuple(map(sum, zip(*records)))


class Dominance:
    """A static nested range tree for sums at points t <= query."""
    def __init__(self, keys):
        self.keys = tuple(keys)
        self.weights = tuple(keys.values())

        @lru_cache(None)
        def build(ids, axis):
            if axis == len(self.keys[0]):
                return ("sum", fold(self.weights[i] for i in ids))
            if len(ids) <= 3:
                return ("leaf", ids)
            values = sorted({self.keys[i][axis] for i in ids})
            if len(values) == 1:
                return ("skip", values[0], build(ids, axis+1))
            split = values[len(values)//2]
            left = tuple(i for i in ids if self.keys[i][axis] < split)
            right = tuple(i for i in ids if self.keys[i][axis] >= split)
            return ("branch", values[0], values[-1], build(ids, axis+1),
                    build(left, axis), build(right, axis))

        self.root = build(tuple(range(len(keys))), 0)

    def query(self, p):
        def visit(node, axis):
            kind = node[0]
            if kind == "sum":
                return node[1]
            if kind == "leaf":
                total = ZERO
                for i in node[1]:
                    if all(x <= y for x, y in zip(self.keys[i][axis:], p[axis:])):
                        total = add(total, self.weights[i])
                return total
            if kind == "skip":
                return ZERO if p[axis] < node[1] else visit(node[2], axis+1)
            _, lo, hi, secondary, left, right = node
            if p[axis] < lo:
                return ZERO
            if hi <= p[axis]:
                return visit(secondary, axis+1)
            return add(visit(left, axis), visit(right, axis))

        return visit(self.root, 0)


def selector_rows(walls, choose_trial):
    chosen, tests = [], []
    for i, take in enumerate(choose_trial):
        bound = scalar(walls[i])
        chosen.append(P[i] if take else bound)
        # Lower bounds take max and upper bounds take min. Ties belong to
        # the leaf; an integer subtraction makes the other branch strict.
        diff = sub(P[i], bound) if i%2 == 0 else sub(bound, P[i])
        tests.append(sub(diff, scalar(1)) if take else sub(scalar(0), diff))
    lo, hi, low, high, first, last = chosen
    tests.extend([sub(hi, lo), sub(high, low), sub(last, first)])
    for cut, outer_sign in ((last, 1), (sub(first, scalar(1)), -1)):
        for shift_i, shift_j in product((False, True), repeat=2):
            ioff = add(sub(hi, lo), scalar(1)) if shift_i else scalar(0)
            joff = add(sub(high, low), scalar(1)) if shift_j else scalar(0)
            x0, y0 = sub(hi, ioff), add(low, joff)
            k = sub(add(cut, x0), y0)
            # Triangle i+j <= k with nonnegative i,j. The two moments
            # equal k(k+1)(k+2)/6, the count is (k+1)(k+2)/2.
            yield tests+[k], (k, x0, y0), outer_sign*(-1)**(shift_i+shift_j)


class CompiledMoments:
    def __init__(self, leaves):
        records = defaultdict(dict)
        for walls, weight in leaves:
            for choice in product((False, True), repeat=6):
                for tests, terms, sign in selector_rows(walls, choice):
                    bounds = {}
                    for constant, *normal in tests:
                        if not any(normal):
                            if constant < 0:
                                break
                            continue
                        normal = tuple(normal)
                        threshold = -constant
                        if normal not in bounds or threshold > bounds[normal]:
                            bounds[normal] = threshold
                    else:
                        normals = tuple(sorted(bounds))
                        template = normals, tuple(row[1:] for row in terms)
                        key = tuple(bounds[n] for n in normals)
                        k, x0, y0 = (v[0] for v in terms)
                        coeff = [k**i for i in range(4)]
                        coeff.extend(x0*k**i for i in range(3))
                        coeff.extend(y0*k**i for i in range(3))
                        weighted = tuple(sign*weight*c for c in coeff)
                        table = records[template]
                        table[key] = add(table.get(key, ZERO), weighted)
        self.trees = [(template, Dominance(group)) for template, group in records.items()]
        self.records = sum(map(len, records.values()))

    def query(self, q):
        count = mx = my = 0
        for (normals, terms), tree in self.trees:
            found = tree.query(tuple(dot(n, q) for n in normals))
            if found == ZERO:
                continue
            lk, lx, ly = (dot(t, q) for t in terms)

            def shifted(start, degree):
                return sum(comb(degree, i)*lk**(degree-i)*found[start+i]
                           for i in range(degree+1))

            def triangle(start):
                return 3*(shifted(start, 2)+3*shifted(start, 1)+2*found[start])

            mass = triangle(0)
            leg = shifted(0, 3)+3*shifted(0, 2)+2*shifted(0, 1)
            count += mass
            mx += triangle(4)+lx*mass-leg
            my += triangle(7)+ly*mass+leg
        assert all(v%6 == 0 for v in (count, mx, my))
        return count//6, mx//6, my//6


def contains(walls, x, y):
    return all(walls[2*i] <= value <= walls[2*i+1] for i, value in enumerate((x, y, y-x)))


def exact_sum(weighted):
    return (sum(w for _, _, w in weighted), sum(x*w for x, _, w in weighted),
            sum(y*w for _, y, w in weighted))


def check():
    walls = ((-3, -1), (0, 3)), ((-3, 1), (2, 3)), ((-6, -2), (-1, 1), (2, 6))
    points = list(product(range(-3, 4), repeat=2))
    leaves, direct = [], []
    for xi, yi, vi in product(*walls):
        z = (*xi, *yi, *vi)
        pts = [(x, y) for x, y in points if contains(z, x, y)]
        if not pts:
            continue
        # Two ordered, noncommuting transitions determine this snapshot.
        u, v = 1, 2
        if vi[0] <= -1:
            u, v = 2*u+v, v
        if yi[1] == 3:
            u, v = u, u+2*v
        weight = u+3*v+(xi[0]+3)
        leaves.append((z, weight))
        direct.extend((x, y, weight) for x, y in pts)
    assert len(direct) == len(points)
    engine = CompiledMoments(leaves)
    rng = Random(202621)
    trials = [(-3, 3, -3, 3, t, t) for t in range(-7, 8)]
    trials.extend((lo, hi, -4, 4, -10, 10) for lo in range(-4, 5) for hi in range(lo, 5))
    trials.extend(tuple(v for _ in range(3) for v in sorted(rng.sample(range(-8, 9), 2)))
                  for _ in range(70))
    for q in trials:
        assert engine.query(q) == exact_sum([p for p in direct if contains(q, *p[:2])])
    # Unbounded bit length of quotes does not change the finite template list.
    big = 10**50+19
    wide = CompiledMoments([((-big, big, -big, big, -2*big, 2*big), 3)])
    assert wide.query((-big, big, -big, big, 0, 0)) == (3*(2*big+1), 0, 0)
    half = (2*big+1)*(big+1)
    positive = big*(big+1)*(2*big+1)//3
    assert wide.query((-big, big, -big, big, 0, 2*big)) == (3*half, -3*positive, 3*positive)
    return len(leaves), engine.records, len(engine.trees), len(trials)+2


if __name__ == "__main__":
    fields = ("leaf cells", "dominance records", "templates", "exact queries")
    print(dict(zip(fields, check())))
