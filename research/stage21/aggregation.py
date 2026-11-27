"""Static wealth and first-moment queries on four-slot integer cells.

Compile directed spanning-tree vertex cones for the fixed old and query
difference constraints. Only the bounds and the scalar wealths vary.
Use orthogonal dominance for summation, including ties and repeated normals.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


class Dominance:
    """Static multilevel range tree, with equal and constant keys compressed."""

    def __init__(self, records):
        keys = list(records)
        self.total = tuple(map(sum, zip(*records.values())))
        self.lo = tuple(map(min, zip(*keys))) if keys[0] else ()
        self.hi = tuple(map(max, zip(*keys))) if keys[0] else ()
        axis = next((j for j, (x, y) in enumerate(zip(self.lo, self.hi)) if x != y), None)
        self.axis = axis
        if axis is None:
            return
        ordered = sorted({z[axis] for z in keys})
        self.mid = ordered[(len(ordered)-1)//2]
        left = {z: records[z] for z in keys if z[axis] <= self.mid}
        self.left = Dominance(left)
        self.right = Dominance({z: records[z] for z in keys if z not in left})
        # When the first nonconstant coordinate is fully covered, the
        # remaining query is a dominance query in one fewer dimension.
        reduced = {}
        for z, value in records.items():
            new = z[axis+1:]
            reduced[new] = add(reduced[new], value) if new in reduced else value
        self.secondary = Dominance(reduced)

    def prefix(self, thresholds):
        if any(q < k for q, k in zip(thresholds, self.lo)):
            return None
        if all(k <= q for k, q in zip(self.hi, thresholds)):
            return self.total
        a = self.axis
        if self.hi[a] <= thresholds[a]:
            return self.secondary.prefix(thresholds[a+1:])
        first = self.left.prefix(thresholds)
        if thresholds[a] <= self.mid:
            return first
        rest = self.right.prefix(thresholds)
        if first is None:
            return rest
        return first if rest is None else add(first, rest)


def tree_chart(d, edges, basis):
    """Linear forms for coordinates of the tree vertex, from vertex 0."""
    adj = [[] for _ in range(d+1)]
    for k, pos in enumerate(basis):
        i, j = edges[pos]
        adj[j].append((i, k, 1))
        adj[i].append((j, k, -1))
    forms = [None]*(d+1)
    forms[0] = (0,)*d
    stack = [0]
    while stack:
        i = stack.pop()
        for j, k, sign in adj[i]:
            if forms[j] is None:
                form = list(forms[i])
                form[k] += sign
                forms[j] = tuple(form)
                stack.append(j)
    return forms if all(z is not None for z in forms) else None


def slack_forms(edges, basis, chart, old_size):
    fixed, mixed = [], []
    for pos, (i, j) in enumerate(edges):
        if pos in basis:
            continue
        form = {pos: 1}
        for k, col in enumerate(basis):
            s = chart[j][k] - chart[i][k]
            if s:
                form[col] = s
        # Each bound b_r is loosened by eps^(r+1), in constraint order.
        # The first nonzero perturbation decides a tied base slack.
        strict = int(form[min(form)] < 0)
        old = tuple((idx, v) for idx, v in form.items() if idx < old_size)
        new = tuple((idx-old_size, v) for idx, v in form.items() if idx >= old_size)
        if new:
            mixed.append((old, new, strict))
        else:
            fixed.append((old, strict))
    return fixed, mixed


def linear(form, data):
    return sum(v*data[i] for i, v in form)


@lru_cache(maxsize=None)
def cone_polynomials(weights):
    """Constant and linear coefficients of exp(ut)/prod(1-exp(wt))."""
    d = len(weights)
    coeff = [F(1)] + [F(0)]*(d+1)
    for w in weights:
        # Coefficients of t/(1-exp(w*t)) through degree six.
        factor = [F(-1, w), F(1, 2), F(-w, 12), 0, F(w**3, 720), 0, F(-w**5, 30240)]
        coeff = [sum(coeff[k-j]*factor[j] for j in range(k+1)) for k in range(d+2)]
    return tuple(tuple(coeff[s-j]/factorial(j) for j in range(s+1)) for s in (d, d+1))


class CompiledTree:
    def __init__(self, d, old_size, edges, basis, chart, cells):
        fixed, varying = slack_forms(edges, basis, chart, old_size)
        surviving = [(old, w) for old, w in cells if w and
                     all(linear(f, old) >= strict for f, strict in fixed)]
        self.index = None
        if not surviving:
            return
        self.d = d
        self.varying = tuple((new, strict) for _, new, strict in varying)
        self.q_forms = []
        old_forms = []
        self.polys = []
        for coord in range(d+1):
            # l_0=(1,...,1), l_i=l_0+e_i. Each cut-subtree sum has one
            # nonzero sign, so these specializations have no zero edge weight.
            form = tuple(sum(chart[j][k]*(1+int(coord == j)) for j in range(1, d+1))
                         for k in range(d))
            self.polys.append(cone_polynomials(tuple(-v for v in form)))
            old_forms.append(tuple((b, v) for b, v in zip(basis, form) if b < old_size))
            self.q_forms.append(tuple((b-old_size, v) for b, v in zip(basis, form) if b >= old_size))
        records = {}
        for old, wealth in surviving:
            key = tuple(-linear(f, old) for f, _, _ in varying)
            values = []
            for f in old_forms:
                alpha = linear(f, old)
                values.extend(wealth*alpha**k for k in range(d+2))
            val = tuple(values)
            records[key] = add(records[key], val) if key in records else val
        self.index = Dominance(records)

    def moments(self, query):
        threshold = tuple(linear(f, query)-strict for f, strict in self.varying)
        data = self.index.prefix(threshold)
        if data is None:
            return None
        d = self.d
        count = 0
        sums = []
        for coord, f in enumerate(self.q_forms):
            beta = linear(f, query)
            start = coord*(d+2)
            full = [sum(comb(k, j)*beta**(k-j)*data[start+j] for j in range(k+1))
                    for k in range(d+2)]
            if coord == 0:
                count = dot(self.polys[coord][0], full)
            sums.append(dot(self.polys[coord][1], full))
        return (count, *(v-sums[0] for v in sums[1:]))


class StaticMoments:
    """Wealth-weighted count and all first moments for a fixed query template."""

    def __init__(self, dimension, old_edges, new_edges, cells):
        self.d = dimension
        edges = [*old_edges, *new_edges]
        self.terms = []
        for basis in combinations(range(len(edges)), dimension):
            chart = tree_chart(dimension, edges, basis)
            if chart is None:
                continue
            term = CompiledTree(dimension, len(old_edges), edges, basis, chart, cells)
            if term.index is not None:
                self.terms.append(term)

    def moments(self, query):
        result = (0,)*(self.d+1)
        for term in self.terms:
            values = term.moments(query)
            if values is not None:
                result = add(result, values)
        return result


def make_inputs(pivot, radius, wealth):
    d = 4+int(pivot)
    offset = 5 if pivot else 0
    edges = []
    base = []
    for idx in range(1, 5):
        edges.extend(((idx, offset), (offset, idx)))
        base.extend((radius, radius))
    if pivot:
        edges.extend(((5, 0), (0, 5)))
        base.extend((radius, radius))
    # Old cells refine the x_1-x_2 and x_4 directions. Include singleton
    # equality layers and repeated normals with different bounds.
    edges.extend(((1, 2), (2, 1), (4, 0), (0, 4)))
    cuts = [(-2*radius, -1), (0, 0), (1, 2*radius)]
    cells = [(tuple([*base, y, -x, v, -u]), wealth[i, j])
             for (i, (x, y)), (j, (u, v)) in product(enumerate(cuts), repeat=2)]
    return d, edges, cells


def expected(pivot, radius, wealth, query):
    d = 4+int(pivot)
    ans = (0,)*(d+1)
    for raw in product(range(-radius, radius+1), repeat=d):
        if pivot:
            y = -raw[4]
            x = [0, *(a+y for a in raw[:4]), y]
        else:
            x = [0, *raw]
        if x[1]-x[3] <= query[0] and x[4] <= query[1]:
            i = (x[1]-x[2] > 0) - (x[1]-x[2] < 0) + 1
            j = (x[4] > 0) - (x[4] < 0) + 1
            w = wealth[i, j]
            ans = add(ans, (w, *(w*v for v in x[1:])))
    return ans


def winner_region(winner, price, feedback):
    """Worst payoff at a tied maximum, then list position as final tie break."""
    ranks = [(g, i) for i, g in enumerate(feedback)]
    rivals = [j for j in range(5) if j != winner]
    edges = [(j, winner) for j in rivals]
    bounds = [price[j] - price[winner] - int(ranks[j] < ranks[winner]) for j in rivals]
    return edges, bounds


def check_market(counts):
    # A full four-slot market and outside option, before and after a feedback
    # splits its old cells and changes their wealth. Use ratio 1 + gain/4.
    base = {(i, j): F(1 + 2*i+j) for i, j in product(range(3), repeat=2)}
    _, old, cells = make_inputs(False, 1, base)
    trial_prices = [(0,0,0,0,0), (0,-1,0,1,-1), (0,2,-1,0,1)]
    feedbacks = [(0,-1,-1,1,1), (0,1,-1,1,-1)]
    old_price, old_feedback = trial_prices[1], feedbacks[0]
    after = []
    for winner in range(5):
        edges, bounds = winner_region(winner, old_price, old_feedback)
        group = [(b + tuple(bounds), w*(1 + F(old_feedback[winner],4))) for b, w in cells]
        after.append((old + edges, group))
    for epoch, blocks in enumerate(([(old, cells)], after)):
        compiled = [[StaticMoments(4, normals, winner_region(w, old_price, old_feedback)[0], group)
                     for normals, group in blocks] for w in range(5)]
        for price, feedback in product(trial_prices, feedbacks):
            score, gain = 0, 0
            for w, terms in enumerate(compiled):
                _, test = winner_region(w, price, feedback)
                moment = tuple(map(sum,zip(*(table.moments(test) for table in terms))))
                score += (moment[w]-price[w]*moment[0]) if w else 0
                gain += feedback[w]*moment[0]
            point_score, point_gain = 0, 0
            for raw in product((-1,0,1), repeat=4):
                x = (0, *raw)
                i = 1+(x[1]>x[2])-(x[1]<x[2])
                j = 1+(x[4]>0)-(x[4]<0)
                wealth = base[i,j]
                if epoch:
                    prior_winner = min(range(5), key=lambda w: (old_price[w]-x[w], old_feedback[w], w))
                    wealth *= 1 + F(old_feedback[prior_winner], 4)
                winner = min(range(5), key=lambda w: (price[w]-x[w], feedback[w], w))
                point_gain += wealth*feedback[winner]
                point_score += wealth*(x[winner]-price[winner])
            assert (score, gain) == (point_score, point_gain)
            counts["full market score and worst-tie payoff after zero or one update"] += 1


def checks():
    counts = Counter()
    for pivot in (False, True):
        r = 1
        # Two snapshots after distinct linear/piecewise updates. A signed
        # channel checks linear aggregate semantics as well as ordinary wealth.
        for version in range(2):
            wealth = {(i,j): (1+2*i+j if version == 0 else (i-1)*(2*j-1))
                      for i, j in product(range(3), repeat=2)}
            d, edges, cells = make_inputs(pivot, r, wealth)
            index = StaticMoments(d, edges, [(1,3), (4,0)], cells)
            counts["compiled nonempty basis tables"] += len(index.terms)
            for q in product((-2,-1,0,1,2), (-1,0,1)):
                got = index.moments(q)
                assert got == expected(pivot, r, wealth, q), (pivot, version, q, got)
                counts["weighted range-and-moment comparisons"] += 1
    # In a 4D box, verify a 258-bit radius and equality faces without iteration.
    r = (1 << 257)+17
    box_edges = [e for i in range(1,5) for e in ((i,0),(0,i))]
    index = StaticMoments(4, box_edges, [(1,0),(0,1)], [((r,)*8,3)])
    for v in (-r, -1, 0, 1, r):
        mass = 3*(2*r+1)**3
        assert index.moments((v,-v)) == (mass, v*mass, 0, 0, 0)
        counts["wide equality slices"] += 1
    check_market(counts)
    return counts


if __name__ == "__main__":
    print(dict(checks()))
