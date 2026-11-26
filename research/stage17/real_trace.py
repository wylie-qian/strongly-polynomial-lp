"""Cold-start traces for the paper's calibrated cofactor rows and label LP.

The compressor below specializes the published request procedure to two
certified cases: small exact integral minor logs (including the first
restart), or bounded non-dyadic minors in a zero-price run. Every returned
entry uses a fixed nearest-dyadic output rule and the paper's cutoff.
"""

from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage15.check_cactus import basis_tableau, determinant
from research.stage15.block_intervals import dot, solve_square
from research.stage16.check_basis import box_maxima, precision
from research.stage17.check_compress import ShortAnswers


def pow2(j):
    return F(1 << j) if j >= 0 else F(1, 1 << -j)


def dyadic_log(x):
    a, b = F(x).as_integer_ratio()
    if a > 0 and not (a & (a-1) or b & (b-1)):
        return a.bit_length() - b.bit_length()
    return None


def signed(v):
    return (v > 0) - (v < 0)


def paired(positive, negative, n):
    assert len(positive) + len(negative) == n
    assert all(dot(a, b) == 0 for a in positive for b in negative)
    return [[*map(F, row), *([F(0)]*n)] for row in positive] + [
        [*([F(0)]*n), *map(F, row)] for row in negative]


def cofactors(rows, fixed):
    return [determinant([[row[i] for i in (*fixed,s)] for row in rows])
            for s in range(len(rows[0]))]


class Restart(Exception):
    pass


class ColdCalibration:
    def __init__(self, positive, negative, n):
        self.n = n
        self.r = len(positive)
        self.rows = paired(positive, negative, n)
        self.cutoff = 10_000*n*n + 6
        self.learned = False
        self.restarts = 0
        self.requests = 0
        self.successful = []
        self.last_proxies = []

    def _request(self, magnitude):
        power = dyadic_log(magnitude)
        self.requests += 1
        if power is None:
            # Strict bounds keep the paper's pre-rounded log inside [-2,2].
            assert F(1,4) < magnitude < 4
        else:
            # Then H for a one-element learned set dominates the log. The
            # peeling stops without a scale and every requested digit tail fits.
            assert abs(power).bit_length() <= self.cutoff + 2
            if not self.learned and abs(power) > 2:
                self.learned = True
                self.restarts += 1
                raise Restart
        return power

    def _row(self, coefficients, dprev, price):
        supported = [i for i, c in enumerate(coefficients) if c]
        logs = {i: self._request(abs(coefficients[i])) for i in supported}
        p = [*price, *(-x for x in price)]
        if all(v is not None for v in logs.values()):
            scores = {i: logs[i] - p[i] for i in supported}
            winner = max(supported, key=scores.get)
            weights = {i: pow2(scores[i]-scores[winner])
                       for i in supported if scores[i]-scores[winner] >= -self.cutoff}
        else:
            # An exact certificate for the rounded logarithm branch. For
            # these rows the proxy error is <= eta and 2 eta <= 2^(-2E).
            assert not self.learned and all(x == 0 for x in price)
            e = pow2(-self.cutoff)
            top = max(abs(coefficients[i]) for i in supported)
            winner = next(i for i in supported if abs(coefficients[i]) == top)
            weights = {}
            for i in supported:
                ratio = abs(coefficients[i]) / top
                assert ratio == 1 or ratio < 1-4*e*e
                assert ratio > 2*e
                grid = round(ratio/e) * e
                assert abs(grid-ratio) + 4*e*e < e/2
                weights[i] = grid
        row = [signed(dprev*c) * weights.get(i,F(0)) for i,c in enumerate(coefficients)]
        measured = None
        if all(v is not None for v in logs.values()):
            side = 1 if supported[0] < self.n else -1
            measured = (side, {i % self.n: v for i,v in logs.items()})
        return winner, row, measured

    def reply(self, price):
        assert len(price) == self.n and all(isinstance(x, int) for x in price)
        output, pivots, measured, dprev = [], [], [], F(1)
        for j in range(self.n):
            coeff = cofactors(self.rows[:j+1],pivots)
            pivot, row, proxies = self._row(coeff, dprev, price)
            measured.append(proxies)
            pivots.append(pivot)
            dprev = coeff[pivot]
            output.append(row)
        self.successful.append(tuple(price))
        self.last_proxies = measured
        return output, tuple(pivots)

    def ask(self, price):
        try:
            return self.reply(price)
        except Restart:
            # This test driver retries the cold zero offer. A later restart
            # would require resetting the search policy before its next call.
            assert not self.successful and all(x == 0 for x in price)
            return self.reply(price)


class RecodedRayCalibration(ColdCalibration):
    """Stage 16 terminal chart with the stage 17 re-encoder on two dyadic rays."""

    def __init__(self, positive, negative):
        n = 2
        super().__init__(positive,negative,n)
        self.eps, accuracy, grid = precision(n)
        self.cutoff = -dyadic_log(grid)
        self.precision = -dyadic_log(accuracy)
        d = 2*n
        # ceil((7d²+8) log2(d+1)) + 1, using exact integer arithmetic.
        size = ((d+1)**(7*d*d+8)-1).bit_length()+1
        k = (2*n*(self.cutoff+5)*(1 << self.cutoff)-1).bit_length()
        self.q = 1 << ((4*size*(1 << k)-1).bit_length())
        ac = (1 << k)*(size+4)*self.q
        self.mtype = (size+1)*ac**(size+1)
        self.engine = ShortAnswers((),self.q,self.mtype)
        self.proxy_pairs = {}

    def _request(self, magnitude):
        try:
            old = super()._request(magnitude)
        except Restart:
            # Initialization formally queries the newly learned index in its
            # fresh epoch. Its exact dyadic log survives the old compressor.
            learned = super()._request(magnitude)
            self.engine = ShortAnswers((learned,),self.q,self.mtype)
            self.proxy_pairs.clear()
            raise
        new = self.engine.answer(old)
        # The selected rays exercise integral short answers throughout.
        assert new is not None and F(new).denominator == 1
        self.proxy_pairs[old] = int(new)
        return int(new)

    def terminal_chart(self, price):
        _,initial = self.ask(price)
        pivots = list(initial)
        exchanges = 0
        while True:
            table, measured = [], []
            for j,anchor in enumerate(pivots):
                fixed = pivots[:j]+pivots[j+1:]
                coeff = cofactors(self.rows,fixed)
                top, row, proxies = self._row(coeff,F(1),price)
                side,logs = proxies
                i,t = anchor % self.n,top % self.n
                gap = (logs[t]-side*price[t])-(logs[i]-side*price[i])
                if gap > 1:
                    pivots[j] = top
                    exchanges += 1
                    break
                table.append([v/row[anchor] for v in row])
                measured.append(proxies)
            else:
                assert all(table[i][s] == int(i == j)
                           for i in range(self.n) for j,s in enumerate(pivots))
                return table,tuple(pivots),self.last_proxies+measured,exchanges


def bounded_vertices(rows, n, lower, upper):
    """Exact small-dimensional LP reference, including lower-dimensional faces."""
    r = len(rows)
    if r == 0:
        return [(F(0),)*n]
    columns = list(zip(*rows))
    ineq = [(tuple(c), upper) for c in columns]
    ineq += [(tuple(-a for a in c), -lower) for c in columns]
    ineq = list(dict.fromkeys((c,b) for c,b in ineq if any(c)))
    result = []
    for chosen in combinations(ineq, r):
        xi = solve_square([c for c,_ in chosen], [b for _,b in chosen])
        if xi is not None and all(dot(c,xi) <= b for c,b in ineq):
            result.append(tuple(dot(c,xi) for c in columns))
    assert result
    return result


def label_lp(rows, n, rank):
    # Triangular pivots of absolute value one bound every feasible
    # coefficient by 2 * 3^n, well below the paper's H. The two LPs use
    # 0 and 1/64 to enclose the genuine lower slack epsilon.
    block = [row[:n] for row in rows[:rank]]
    lo = list(map(max, zip(*bounded_vertices(block,n,F(0),F(2)))))
    hi = list(map(max, zip(*bounded_vertices(block,n,F(-1,64),F(2)))))
    labels = []
    for a,b in zip(lo,hi):
        if a >= F(1,4):
            labels.append(1)
        elif b < F(1,4):
            labels.append(-1)
        else:
            eps = pow2(-1000*n*n)
            maxes = list(map(max, zip(*bounded_vertices(block,n,-eps,F(2)))))
            return tuple(1 if v >= F(1,4) else -1 for v in maxes)
    return tuple(labels)


def exact_diagonal_chart(original, short, pivots, n):
    """Return a positive coordinate scaling original -> short, or None."""
    a, b = basis_tableau(original,pivots), basis_tableau(short,pivots)
    if a is None or b is None:
        return None
    edges = [[] for _ in range(n)]
    for i,pivot in enumerate(pivots):
        for j in range(n):
            if j in pivots:
                continue
            if signed(a[i][j]) != signed(b[i][j]):
                return None
            if a[i][j]:
                ratio = b[i][j] / a[i][j]
                edges[pivot].append((j,ratio))
                edges[j].append((pivot,1/ratio))
    d = [None]*n
    for root in range(n):
        if d[root] is not None:
            continue
        d[root] = F(1)
        queue = deque([root])
        while queue:
            i = queue.popleft()
            for j,ratio in edges[i]:
                predicted = d[i]*ratio
                if d[j] is None:
                    d[j] = predicted
                    queue.append(j)
                elif d[j] != predicted:
                    return None
    assert all(d[pivot]*b[i][j] == a[i][j]*d[j]
               for i,pivot in enumerate(pivots) for j in range(n))
    return d


def chart_signs(original, negative, returned, pivots, n):
    r = len(original)
    short = [row[:n] for row in returned[:r]]
    d = exact_diagonal_chart(original,short,pivots[:r],n)
    if d is None:
        return None
    basis = pivots[:r]
    tableau = basis_tableau(short,basis)
    dual = []
    for j in range(n):
        if j not in basis:
            y = [F(0)]*n
            y[j] = F(1)
            for k,i in enumerate(basis):
                y[i] = -tableau[k][j]
            dual.append(y)
    points = bounded_vertices(short,n,F(0),F(1))
    dual_points = bounded_vertices(dual,n,F(0),F(1))
    for y in points:
        recovered = [v/f for v,f in zip(y,d)]
        assert all(v >= 0 for v in recovered) and all(dot(recovered,b) == 0 for b in negative)
    for y in dual_points:
        recovered = [v*f for v,f in zip(y,d)]
        assert all(v >= 0 for v in recovered) and all(dot(recovered,a) == 0 for a in original)
    pos = [any(y[i] > 0 for y in points) for i in range(n)]
    neg = [any(y[i] > 0 for y in dual_points) for i in range(n)]
    assert all(a != b for a,b in zip(pos,neg))
    return tuple(1 if a else -1 for a in pos)


def directed_boost(row, target, prices):
    """Use a measured nonnegative row to lift the target to 1/4 of its peak."""
    assert min(row) >= 0 and row[target] > 0
    ratio = max(row) / (4*row[target])
    k = max(0, ratio.numerator.bit_length()-ratio.denominator.bit_length())
    if pow2(k) < ratio:
        k += 1
    p = list(prices)
    p[target] -= k
    return tuple(p)


def add_spreads(edges, proxy_rows):
    """Aggregate all pair constraints in new single-side cofactor rows."""
    for side, logs in proxy_rows:
        for i, fi in logs.items():
            for j, fj in logs.items():
                # p_i >= p_j + side * (f_i-f_j) - radius.
                weight = side*(fi-fj)
                if (j,i) not in edges or weight > edges[j,i]:
                    edges[j,i] = weight


def balanced_price(edges, n):
    """Maximum cycle mean (Karp) and feasible potentials at that radius."""
    neighbors = [{i: 0} for i in range(n)]
    for (u,v),w in edges.items():
        neighbors[u][v] = w
    radius = F(0)
    remaining = set(range(n))
    while remaining:
        root = min(remaining)
        component, queue = {root}, deque([root])
        while queue:
            u = queue.popleft()
            for v in neighbors[u]:
                if v not in component:
                    component.add(v)
                    queue.append(v)
        # Both orientations occur for each compared pair.
        remaining.difference_update(component)
        size = len(component)
        paths = [{root: F(0)}]
        for _ in range(size):
            current = {}
            for u,value in paths[-1].items():
                for v,w in neighbors[u].items():
                    if v not in current or value+w > current[v]:
                        current[v] = value+w
            paths.append(current)
        for v, value in paths[-1].items():
            bound = min(F(value-prev[v],size-k) for k,prev in enumerate(paths[:-1])
                        if v in prev)
            radius = max(radius,bound)

    # A super-source with zero arcs makes all potentials initially zero.
    price = [F(0)]*n
    for _ in range(n-1):
        for (u,v),weight in edges.items():
            price[v] = max(price[v],price[u]+weight-radius)
    assert all(price[v] >= price[u]+weight-radius for (u,v),weight in edges.items())
    return radius,tuple(price)


def joint_repricing():
    n = 4
    cutoff = 10_000*n*n+6
    length1, length2 = cutoff+35, cutoff+67
    a, b = pow2(-length1), pow2(-length2)
    positive = [[1,a,0,0],[0,0,1,-b]]
    negative = [[-a,1,0,0],[0,0,b,1]]
    cal = ColdCalibration(positive,negative,n)
    cold,_ = cal.ask((0,)*n)
    assert label_lp(cold,n,2) == (1,-1,1,-1)

    def cut_count(rows):
        return sum(row[i + (n if side < 0 else 0)] == 0
                   for (side,logs),row in zip(cal.last_proxies,rows) for i in logs)

    before = cut_count(cold)
    edges = {}
    add_spreads(edges,cal.last_proxies)
    radius, price = balanced_price(edges,n)
    assert radius == 0 and price == (length1,0,length2,0)
    after,pivots = cal.ask(tuple(int(x) for x in price))
    assert (before, cut_count(after)) == (4,0)
    assert label_lp(after,n,2) == chart_signs(positive,negative,after,pivots,n) == (1,1,-1,-1)
    assert cal.restarts == 1
    # An inconsistent pair of observations tests fractional optima and a
    # disconnected singleton independently of the real LP trajectory above.
    check_edges = {}
    add_spreads(check_edges,[(1,{0:0,1:0}),(-1,{0:1,1:0})])
    assert balanced_price(check_edges,3) == (F(1,2),(0,F(1,2),0))
    return tuple(cal.successful), before, cut_count(after)


def recoded_rays():
    n, length = 2, 40
    traces = []
    for side in (1,-1):
        positive = [[1,side*pow2(-length)]]
        negative = [[-side*pow2(-length),1]]
        cal = RecodedRayCalibration(positive,negative)
        assert (cal.precision,cal.cutoff,cal.q) == (25,33,1 << 52)
        first,_,seen,exchanges = cal.terminal_chart((0,0))
        initial_max = box_maxima(first,-cal.eps,F(2))
        assert initial_max == [1,0,0,1] and exchanges == 0
        edges = {}
        add_spreads(edges,seen)
        radius,p = balanced_price(edges,n)
        assert radius == 0 and p == (length,0)
        final,pivots,_,exchanges = cal.terminal_chart(tuple(map(int,p)))
        assert exchanges == 0 and pivots == (0,2)
        maxima = box_maxima(final,-cal.eps,F(2))
        labels = tuple(1 if x >= F(1,4) else -1 for x in maxima[:n])
        assert labels == chart_signs(positive,negative,final,pivots,n) == (side,side)
        assert maxima == ([1,1,cal.eps,cal.eps] if side == 1 else [cal.eps,cal.eps,1,1])
        assert cal.proxy_pairs == {0:0,-40:-40,-80:-80} and cal.restarts == 1
        assert cal.engine.new == cal.engine.old == (-40,)
        traces.append((side,tuple(cal.successful),labels))
    return traces


def incompatible_cold_spreads():
    n = 4
    cutoff = 10_000*n*n+6
    length = 2*cutoff+8
    tiny,half = pow2(-length-1),F(1,2)
    positive = [[1,0,half,tiny],[0,1,half,half]]
    negative = [[-half,-half,1,0],[-tiny,-half,0,1]]
    cal = ColdCalibration(positive,negative,n)
    out,_ = cal.ask((0,)*n)
    edges = {}
    add_spreads(edges,cal.last_proxies)
    radius,_ = balanced_price(edges,n)
    assert radius == F(length,2) > cutoff and cal.restarts == 1
    assert label_lp(out,n,2) == (1,1,1,1)
    return cutoff,radius.numerator


def exact_charts():
    counts = Counter()
    for entries in product((-1,0,1),repeat=4):
        x,y,z,w = entries
        positive = [[1,0,x,y],[0,1,z,w]]
        negative = [[-x,-z,1,0],[-y,-w,0,1]]
        cal = ColdCalibration(positive,negative,4)
        out,pivots = cal.ask((0,)*4)
        signs = chart_signs(positive,negative,out,pivots,4)
        assert signs == label_lp(out,4,2) and cal.restarts == 0
        counts["cold charts"] += 1
        counts["verified coordinates"] += len(signs)
    return dict(counts)


def missed_positive():
    positive, negative = [[F(1,4),4]],[[-1,F(1,16)]]
    cal = ColdCalibration(positive,negative,2)
    first,pivots = cal.ask((0,0))
    assert label_lp(first,2,1) == (-1,1)
    assert chart_signs(positive,negative,first,pivots,2) == (1,1)
    price = directed_boost(first[0][:2],0,(0,0))
    second,_ = cal.ask(price)
    assert price == (-2,0) and label_lp(second,2,1) == (1,1)
    assert cal.restarts == 0
    return list(zip(cal.successful, [(-1,1),(1,1)]))


def unrounded_cycle():
    positive = [[1,0,F(1,2),F(1,2)],[0,1,F(1,2),F(1,3)]]
    negative = [[F(-1,2),F(-1,2),1,0],[F(-1,2),F(-1,3),0,1]]
    cal = ColdCalibration(positive,negative,4)
    out,pivots = cal.ask((0,)*4)
    assert pivots[:2] == (0,1) and cal.restarts == 0
    assert out[1][3] != F(1,3)
    assert chart_signs(positive,negative,out,pivots,4) is None
    assert label_lp(out,4,2) == (1,1,1,1)


def censored_pair(power, n=2):
    cutoff = 10_000*n*n+6
    length = cutoff + (1 << power)
    small = pow2(-length)
    trace = []
    for sign in (1,-1):
        units = [[int(j == i) for j in range(n)] for i in range(n)]
        positive = [[1,sign*small,*([0]*(n-2))],*units[2:]]
        negative = [[-sign*small,1,*([0]*(n-2))]]
        cal = ColdCalibration(positive,negative,n)
        for delta in (0,1,(1 << power)//2,(1 << power)-1):
            out,pivots = cal.ask((delta,*([0]*(n-1))))
            assert out == paired([units[0],*units[2:]],[units[1]],n)
            assert label_lp(out,n,n-1) == (1,-1,*([1]*(n-2)))
            assert chart_signs(positive,negative,out,pivots,n) is None
        # Only dimension, cutoff, and the short rows seen so far enter this
        # rule. It requires O(cutoff) bits; the huge coordinate scaling itself
        # is never formed. The family promise bounds L, not the input height.
        jump = (1 << cutoff) + cutoff + 1
        assert length <= 1 << cutoff
        out,pivots = cal.ask((jump,*([0]*(n-1))))
        assert pivots[0] == 1 and out[0][1] == sign and cal.restarts == 1
        trace.append((n,power,sign,len(cal.successful),cal.restarts))
    return trace


if __name__ == "__main__":
    print(exact_charts())
    print("No-restart matrix-directed trace:", missed_positive())
    print("Two-block cofactor repricing (prices, cuts before and after):", joint_repricing())
    print("Recoded low-precision rays (sign, actual prices, terminal labels):", recoded_rays())
    print("Incompatible real cold rows (cutoff, optimal spread):", incompatible_cold_spreads())
    unrounded_cycle()
    print("Non-dyadic zero-price cycle: exact chart test correctly declines.")
    plateaus = [row for k in (4,12,18) for row in censored_pair(k)]
    plateaus += [row for n in (3,4,5) for row in censored_pair(n,n)]
    print("Native two-sided plateaus and direct long probes:", plateaus)
