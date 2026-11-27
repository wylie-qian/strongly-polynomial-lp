"""Deterministic weighted representatives for four-slot price feedback.

Kernel checks use exact arithmetic. The small hierarchy checks repeated
nonnegative lazy maps against dense reference measures; the large-radius
leaf uses symbolic integer-point counting. Run this file from any directory.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage16.symbolic_pool import _box, _moment, _tighten
from research.stage17.check_history_index import domain, symbolic_moments


def directions(d):
    return tuple(combinations(range(d+1), 2))


def gain(x, side, price, feedback):
    """The last four physical coordinates are the menu; index zero is outside."""
    values = [0, *(v-side*p for v, p in zip(x[1:], price))]
    signs = [0, *(side*v for v in feedback)]
    return min(s for v, s in zip(values, signs) if v == max(values))


def weighted_sum(mu, fn):
    return sum((w*fn(x) for x, w in mu.items()), F(0))


def quantile_buckets(mu, direction, k):
    i, j = direction
    projected = Counter()
    for x, w in mu.items():
        projected[x[i]-x[j]] += w
    target = sum(projected.values()) / F(k)
    bins, bucket, mass = {}, 0, F(0)
    for z, weight in sorted(projected.items()):
        if weight > target:
            bucket += bool(mass)
            bins[z] = bucket
            bucket += 1
            mass = F(0)
        else:
            if mass + weight > target:
                bucket += 1
                mass = F(0)
            bins[z] = bucket
            mass += weight
    assert len(set(bins.values())) <= 4*k+1
    totals = Counter()
    distinct = Counter()
    for z, b in bins.items():
        totals[b] += projected[z]
        distinct[b] += 1
    assert all(distinct[b] == 1 or v <= target for b, v in totals.items())
    return bins


def finite_summary(mu, k):
    if not mu:
        return {}
    d = len(next(iter(mu)))-1
    axes = directions(d)
    bins = [quantile_buckets(mu, ij, k) for ij in axes]
    cells = {}
    for x, w in sorted(mu.items()):
        if w == 0:
            continue
        key = tuple(axis[x[i]-x[j]] for axis, (i, j) in zip(bins, axes))
        rep, old_weight = cells.get(key, (x, 0))
        cells[key] = rep, old_weight+w
    result = dict(cells.values())
    assert sum(result.values()) == sum(mu.values())
    return result


def mesh_endpoint(lo, width, residue, j, k):
    # The quotient is exact because the residue accompanies the permanent bound.
    return lo + (width-residue)*F(j, k) + (j*residue)//k


def axis_bins(lo, hi, k):
    width = hi-lo
    if width < k:
        return [(u, u) for u in range(lo, hi+1)]
    # The reference test obtains the residue of the input here. In the
    # register program residues travel alongside each permanent DBM bound.
    cuts = [mesh_endpoint(lo, width, width % k, j, k) for j in range(k)] + [hi+1]
    assert all(int(x) == x for x in cuts)
    return [(int(low), int(right)-1) for low, right in zip(cuts, cuts[1:])]


def symbolic_leaf(bounds, k, pivot, radius):
    """The same ten directions work on the five raw pivot coordinates."""
    axes = directions(len(bounds)-1)
    bins = [axis_bins(-bounds[j][i], bounds[i][j], k) for i, j in axes]
    result = {}

    def visit(zone, h):
        if h == len(axes):
            mass = symbolic_moments(zone, radius, True)[0] if pivot else _moment(zone, 0)
            # Column zero is a feasible shortest-path potential.
            x = tuple(row[0] for row in zone)
            assert x not in result and mass > 0
            result[x] = mass
            return
        i, j = axes[h]
        for lo, hi in bins[h]:
            child = _tighten(zone, i, j, hi)
            if child is not None:
                child = _tighten(child, j, i, -lo)
            if child is not None:
                visit(child, h+1)

    visit(bounds, 0)
    return result


def leaf_checks():
    counts = Counter()
    for radius, pivot, dim in [(4, False, 2), (2, True, 4), (2, False, 4)]:
        bounds = domain(radius, pivot) if dim == 4 else _box(dim+1, radius)
        bounds = _tighten(bounds, 1, 2, radius//2)
        sample = symbolic_leaf(bounds, 2, pivot, radius)
        rng = range(-2*radius, 2*radius+1) if pivot else range(-radius, radius+1)
        mu = {}
        for coords in product(rng, repeat=dim):
            x = (0, *coords)
            if any(x[i]-x[j] > bounds[i][j] for i in range(dim+1) for j in range(dim+1)):
                continue
            weight = (2*radius+1-max(x)+min(x)) if pivot else 1
            if weight:
                mu[x] = weight
        assert sum(sample.values()) == sum(mu.values())
        assert set(sample) <= set(mu)
        axes = directions(dim)
        # The true sum and quotient multiplicities must agree cell by cell.
        bins = [axis_bins(-bounds[j][i], bounds[i][j], 2) for i, j in axes]

        def signature(x):
            return tuple(next(k for k, (l, u) in enumerate(parts) if l <= x[i]-x[j] <= u)
                         for parts, (i, j) in zip(bins, axes))
        true_cells, sample_cells = Counter(), Counter()
        for x, w in mu.items():
            true_cells[signature(x)] += w
        for x, w in sample.items():
            sample_cells[signature(x)] += w
        assert true_cells == sample_cells
        counts["finite leaf cells"] += len(sample)
        counts["raw expert multiplicity"] += sum(mu.values())
    # Independent rectangle sum, using huge input and no lattice enumeration.
    radius = (1 << 129)+19
    assert sum(symbolic_leaf(_box(3, radius), 3, False, radius).values()) == (2*radius+1)**2
    return counts


def matmul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b)) for row in a)


EYE = ((F(1), F(0)), (F(0), F(1)))


def transform(mat, measures):
    outputs = []
    for row in mat:
        out = Counter()
        for coefficient, mu in zip(row, measures):
            if coefficient:
                for x, w in mu.items():
                    out[x] += coefficient*w
        outputs.append(out)
    return outputs


class Node:
    """A fixed small spatial hierarchy with exact nonnegative lazy matrices."""

    def __init__(self, samples, k, depth=0):
        self.k = k
        self.points = tuple(x for x, _ in samples)
        self.lazy = EYE
        self.children = []
        if depth < 2:
            direction = depth % (len(self.points[0])-1) + 1
            ordered = sorted(samples, key=lambda item: (item[0][direction], item[0]))
            middle = len(ordered)//2
            self.children = [Node(part, k, depth+1) for part in (ordered[:middle], ordered[middle:])]
            self.rebuild()
        else:
            self.exact_leaf = [dict((x, pair[j]) for x, pair in samples) for j in range(2)]
            self.bare = [finite_summary(mu, k) for mu in self.exact_leaf]

    def rebuild(self):
        united = [Counter(), Counter()]
        for child in self.children:
            for out, part in zip(united, child.read()):
                out.update(part)
        self.bare = [finite_summary(mu, self.k) for mu in united]

    def read(self):
        return transform(self.lazy, self.bare)

    def error_certificate(self, fn):
        """Reconstruct the local errors on the current spatial hierarchy only."""
        if self.children:
            child_results = [child.error_certificate(fn) for child in self.children]
            actual = [sum(info[0][j] for info in child_results) for j in range(2)]
            budgets = [sum(info[1][j] for info in child_results) for j in range(2)]
            previous = [sum(weighted_sum(child.read()[j],fn) for child in self.children)
                        for j in range(2)]
        else:
            actual = [weighted_sum(mu,fn) for mu in self.exact_leaf]
            previous, budgets = actual, [F(0), F(0)]
        for j in range(2):
            budgets[j] += abs(previous[j]-weighted_sum(self.bare[j],fn))
        actual = [sum(c*w for c,w in zip(row,actual)) for row in self.lazy]
        budgets = [sum(c*w for c,w in zip(row,budgets)) for row in self.lazy]
        assert all(abs(v-weighted_sum(mu,fn)) <= err
                   for v, mu, err in zip(actual,self.read(),budgets))
        return actual, budgets

    def update(self, selected, mat):
        if all(x in selected for x in self.points):
            self.lazy = matmul(mat, self.lazy)
            return
        if not any(x in selected for x in self.points):
            return
        if self.children:
            for child in self.children:
                child.lazy = matmul(self.lazy, child.lazy)
            self.lazy = EYE
            for child in self.children:
                child.update(selected, mat)
            self.rebuild()
            return
        self.exact_leaf = transform(self.lazy, self.exact_leaf)
        self.lazy = EYE
        for x in self.points:
            if x not in selected:
                continue
            old = [mu[x] for mu in self.exact_leaf]
            for mu, row in zip(self.exact_leaf, mat):
                mu[x] = sum(c*w for c, w in zip(row, old))
        self.bare = [finite_summary(mu, self.k) for mu in self.exact_leaf]


def observed_gain_discrepancy(true, approx, k):
    """Verify a stronger observed bound from the true mass of mixed cells."""
    axes = directions(2)
    bins = [quantile_buckets(true, axis, k) for axis in axes]
    regions = defaultdict(list)
    for x, w in true.items():
        regions[tuple(axis[x[i]-x[j]] for axis, (i,j) in zip(bins, axes))].append((x,w))
    results = Counter()
    last_side = 1
    for price in product(range(-2,3), repeat=2):
        for feedback in product((-1,1), repeat=2):
            last_side = -last_side
            def fn(x):
                return gain(x, last_side, price, feedback)
            exact = weighted_sum(true, fn)
            compact = weighted_sum(approx, fn)
            bad_mass = sum(sum(w for _, w in items) for items in regions.values()
                           if len({fn(x) for x, _ in items}) > 1)
            assert abs(exact-compact) <= 2*bad_mass
            assert bad_mass <= len(axes)*sum(true.values())/F(k)
            results["gain queries"] += 1
            results["nonzero gain errors"] += exact != compact
    return results


def history_checks():
    rng = Random(1721)
    samples = [((0, *p), (F(rng.randrange(1,8)), F(rng.randrange(1,7))))
               for p in product(range(-4,5), repeat=2)]
    exact = [Counter({x:w[i] for x,w in samples}) for i in range(2)]
    first = finite_summary(exact[0], 3)
    counts = observed_gain_discrepancy(exact[0], first, 3)
    assert counts["nonzero gain errors"] > 0
    tree = Node(samples, 3)
    for t in range(35):
        i,j = rng.choice(directions(2))
        cutoff = rng.randrange(-5,6)
        selected = {x for x, _ in samples if t % 4 == 0 or x[i]-x[j] <= cutoff}
        mat = (((F(1,2), F(1,4)), (F(1,2), F(3,4))) if t % 2 else
               ((F(1), F(1,16)), (F(0), F(7,8))))
        tree.update(selected, mat)
        for x in selected:
            v = [mu[x] for mu in exact]
            for mu, row in zip(exact, mat):
                mu[x] = sum(c*w for c,w in zip(row,v))
        for side_index, (mu, small) in enumerate(zip(exact, tree.read())):
            total = sum(mu.values())
            assert total == sum(small.values())
            counts["component mass checks"] += 1
            upper = 3*2*len(directions(2))*total/F(3)
            for _ in range(2):
                price = [rng.randrange(-4,5) for _ in range(2)]
                feedback = [rng.choice((-1,1)) for _ in range(2)]
                fn = lambda x: gain(x, 1, price, feedback)
                assert abs(weighted_sum(mu, fn)-weighted_sum(small, fn)) <= upper
                counts["updated feedback checks"] += 1
                if t % 5 == 0:
                    actual, budget = tree.error_certificate(fn)
                    assert actual[side_index] == weighted_sum(mu, fn)
                    counts["spatial error certificates"] += 1
                    if budget[side_index] < total/2:
                        counts["certificates below half the mass"] += 1
    assert counts["certificates below half the mass"] > 0
    return counts


def settlement_checks():
    """Clear the two-sided representative market and inspect every actual reply."""
    counts = Counter()
    eta = F(35,512)
    for seed in range(8):
        rng = Random(2100+seed)
        xset = [(0,*v) for v in product(range(-3,4), repeat=2)]
        pools = [Counter({x:rng.randrange(1,24) for x in xset}) for _ in range(2)]
        sketches = [finite_summary(mu,3) for mu in pools]
        sides = (1,-1)
        def energy(p):
            return sum(weighted_sum(mu,lambda x: max(0,*(z-h*y for z,y in zip(x[1:],p))))
                       for h,mu in zip(sides,sketches))
        p = min(product(range(-4,5), repeat=2),key=energy)
        total = sum(sum(mu.values()) for mu in pools)
        for feedback in product((-1,1),repeat=2):
            g = [lambda x, h=h: gain(x,h,p,feedback) for h in sides]
            sampled = sum(weighted_sum(mu,fn) for mu,fn in zip(sketches,g))
            raw = sum(weighted_sum(mu,fn) for mu,fn in zip(pools,g))
            assert sampled <= 0
            # Measured exact discrepancies give a much sharper finite-instance
            # charge than the coarse union bound at this toy K=3.
            cert = sum(abs(weighted_sum(a,fn)-weighted_sum(b,fn))
                       for a,b,fn in zip(pools,sketches,g))/total
            charged_total = sum(weighted_sum(mu,lambda x,fn=fn:1+eta*(fn(x)-cert))
                                for mu,fn in zip(pools,g))
            assert charged_total <= total
            counts["all-feedback settlements"] += 1
            counts["positive uncharged gains"] += raw > 0
    plus = {(0,i):F(1) for i in range(4)}
    minus = {(0,4):F(1,2)}
    brief = finite_summary(plus, 2)
    assert brief == {(0,0):2, (0,2):2}
    def line_energy(p):
        return weighted_sum(brief,lambda x:max(0,x[1]-p)) + max(0,4+p)/F(2)
    p = min(range(-5,6), key=line_energy)
    assert p == 2
    for v in (-1,1):
        pos = lambda x: gain(x,1,(p,),(v,))
        neg = lambda x: gain(x,-1,(p,),(v,))
        estimated = weighted_sum(brief,pos)+weighted_sum(minus,neg)
        actual = weighted_sum(plus,pos)+weighted_sum(minus,neg)
        assert estimated <= 0
        assert actual <= F(1,9)*(sum(plus.values())+sum(minus.values()))
        counts["all-feedback settlements"] += 1
        counts["positive uncharged gains"] += actual > 0
    assert counts["positive uncharged gains"] >= 1
    return counts


def circulation_price(menus, items):
    """Tiny exact verifier using residual cycles, independent of the grid search."""
    bank = items + len(menus)
    size = bank + 1
    large = 1 + sum(w for _, w, _ in menus)
    bounds = []
    for e, (side, weight, options) in enumerate(menus, items):
        bounds.append((bank, e, 0, weight) if side == 1 else (e, bank, 0, weight))
        for i, bid in options:
            bounds.append((e, i, -bid, large) if side == 1 else (i, e, -bid, large))
    flow = [F(0)]*len(bounds)
    while True:
        edges = []
        for k, ((u, v, cost, cap), sent) in enumerate(zip(bounds, flow)):
            if sent < cap:
                edges.append((u, v, cost, cap-sent, k, 1))
            if sent > 0:
                edges.append((v, u, -cost, sent, k, -1))
        dist = [0]*size
        prev = [None]*size
        for _ in range(size):
            changed = None
            for edge in edges:
                u, v, cost, *_ = edge
                if dist[u]+cost < dist[v]:
                    dist[v] = dist[u]+cost
                    prev[v] = edge
                    changed = v
            if changed is None:
                p = tuple(dist[bank]-dist[i] for i in range(items))
                value = -sum(edge[2]*sent for edge, sent in zip(bounds, flow))
                return p, value
        # Following predecessors from the last relaxation on pass |V|
        # enters a negative cycle. Any such cycle suffices for small tests.
        vertex = changed
        for _ in range(size):
            vertex = prev[vertex][0]
        cycle, start = [], vertex
        while True:
            edge = prev[vertex]
            cycle.append(edge)
            vertex = edge[0]
            if vertex == start:
                break
        assert sum(edge[2] for edge in cycle) < 0
        amount = min(edge[3] for edge in cycle)
        for _, _, _, _, k, delta in cycle:
            flow[k] += amount*delta


def circulation_checks():
    counts = Counter()
    for case in range(36):
        rng = Random(21000+case)
        items = 2
        menus = []
        for e in range(4):
            side = 1 if case == 0 or e%2 == 0 else -1
            options = [(i, rng.randint(-4,4)) for i in range(items) if rng.randrange(5)]
            if options and e == 1:
                options.append((options[0][0], rng.randint(-4,4)))
            menus.append((side, F(rng.randrange(1,6),2**rng.randrange(4)), options))

        def energy(p):
            return sum(w*max([0]+[d-side*p[i] for i,d in options])
                       for side,w,options in menus)

        p, primal = circulation_price(menus, items)
        assert all(isinstance(val,int) for val in p)
        assert energy(p) == min(energy(q) for q in product(range(-4,5),repeat=items)) == primal
        for reply in product((-1,1), repeat=items):
            tot = F(0)
            for side, w, options in menus:
                utilities = [(0,0)]+[(d-side*p[i],side*reply[i]) for i,d in options]
                height = max(x for x,_ in utilities)
                tot += w*min(g for x,g in utilities if x == height)
            assert tot <= 0
            counts["network feedback checks"] += 1
        counts["network vs grid optima"] += 1
    return counts


if __name__ == "__main__":
    print(dict(leaf_checks()+history_checks()+settlement_checks()+circulation_checks()))
