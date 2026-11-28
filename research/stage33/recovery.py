"""Check exact support from terminal charts and rank-one candidate fibres."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from random import Random
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'research' / 'stage16'))

from check_lp import kernel, solve_equalities
from research.stage15.check_cactus import determinant, independent_rows
from research.stage25.calibration import exact_labels
from research.stage26.basis import ShadowChart, parameters
from research.stage31.rates import strict_quota
from research.stage32.rates import FLOW_SLACK, decimal9, phase_parameters
from research.stage32.recovery import (
    PolynomialMother, System, dot, duality_rows, original_certificate, pair_data,
    polynomial_product, support_solution, symbolic_chart,
)


def sign(value):
    return (value > 0) - (value < 0)


def leading_sign(coefficients):
    return sign(next((value for value in coefficients if value), 0))


def unit_table(values):
    return [tuple(int(i == j) for j in range(len(values))) + tuple(row)
            for i, row in enumerate(values)]


class NumericChart:
    def __init__(self, values):
        self.values = values
        self.signs = [[sign(value) for value in row] for row in values]

    def compare(self, owner, left, right, row):
        x = self.values
        return sign(x[row][right] * x[owner][left] - x[row][left] * x[owner][right])

    def principal_sign(self, owners, columns):
        return sign(determinant([[self.values[i][j] for j in columns] for i in owners]))


class SymbolicChart:
    """Read a terminal basis and its complement from the same polynomial mother."""

    def __init__(self, mother, pivots, dual=False):
        self.mother, self.pivots, self.dual = mother, tuple(pivots), dual
        self.tails = tuple(i for i in range(mother.size) if i not in pivots)
        self.base_sign = leading_sign(mother.polynomial(self.pivots))
        assert self.base_sign
        raw = [[self.minor((i,), (j,)) for j in range(len(self.tails))]
               for i in range(len(pivots))]
        if dual:
            raw = [[tuple(-a for a in entry) for entry in col] for col in zip(*raw)]
        self.raw = raw
        self.signs = [[self.base_sign * leading_sign(entry) for entry in row] for row in raw]

    def minor(self, rows, columns):
        changed = list(self.pivots)
        for i, j in zip(rows, columns, strict=True):
            changed[i] = self.tails[j]
        return self.mother.polynomial(tuple(changed))

    def compare(self, owner, left, right, row):
        raw = self.raw
        a = polynomial_product(raw[row][right], raw[owner][left])
        b = polynomial_product(raw[row][left], raw[owner][right])
        return leading_sign(x - y for x, y in zip(a, b, strict=True))

    def principal_sign(self, owners, columns):
        if self.dual:
            return (-1)**len(owners) * self.base_sign * leading_sign(self.minor(columns, owners))
        return self.base_sign * leading_sign(self.minor(owners, columns))

    def physical(self, rows, columns):
        pivots, tails = (self.tails, self.pivots) if self.dual else (self.pivots, self.tails)
        return {pivots[i] for i in rows} | {tails[j] for j in columns}


def components_in_order(rows, edges):
    reachable = {}
    for i in rows:
        seen, pending = {i}, [i]
        while pending:
            adjacent = edges[pending.pop()] - seen
            seen.update(adjacent)
            pending.extend(adjacent)
        reachable[i] = seen
    left, components = set(rows), []
    while left:
        node = min(left)
        component = tuple(sorted(i for i in left if node in reachable[i] and i in reachable[node]))
        left.difference_update(component)
        components.append(component)
    return sorted(components, key=lambda c: sum(c[0] in reachable[j] for j in rows))


def classify(chart, restriction=None):
    """Determine all positive coordinates of the cone in the selected rows."""
    signs = chart.signs
    rows = tuple(range(len(signs))) if restriction is None else tuple(sorted(restriction))
    owner_columns = {i: [] for i in rows}
    edges = {i: set() for i in rows}
    forced, mixed, clean = set(), {}, {}
    for j in range(len(signs[0])):
        positive = {i for i in rows if signs[i][j] > 0}
        negative = {i for i in rows if signs[i][j] < 0}
        if not negative:
            clean[j] = positive
        elif not positive:
            forced.update(negative)
        elif len(positive) > 1:
            return None
        else:
            i = next(iter(positive))
            mixed[j] = i, negative
            owner_columns[i].append(j)
            for k in negative:
                edges[k].add(i)

    components, tight = [], set()
    for block in components_in_order(rows, edges):
        chosen = {}
        for i in block:
            columns = owner_columns[i]
            if columns:
                j = next((j for j in columns if all(chart.compare(i, j, k, row) >= 0
                                                     for k in columns for row in block if row != i)), None)
                if j is None:
                    return None
                chosen[i] = j
        kind = 'strict'
        for length in range(1, len(block) + 1):
            owners = tuple(i for i in block[:length] if i in chosen)
            signed = chart.principal_sign(owners, tuple(chosen[i] for i in owners))
            if signed <= 0:
                kind = 'critical' if signed == 0 and length == len(block) else 'blocked'
                break
        if kind == 'blocked':
            forced.update(block)
        if kind == 'critical':
            for i, choice in chosen.items():
                for j in owner_columns[i]:
                    if all(chart.compare(i, choice, j, row) == 0 for row in block if row != i):
                        tight.add(j)
                        forced.update(mixed[j][1].difference(block))
        components.append((block, chosen, kind))

    for block, _, _ in reversed(components):
        if forced.intersection(block):
            forced.update(block)
            forced.update(i for i in rows if edges[i].intersection(block))
    positive_rows = set(rows) - forced
    columns = {j for j, support in clean.items() if support.intersection(positive_rows)}
    columns.update(j for j, (owner, _) in mixed.items() if owner in positive_rows and j not in tight)
    return positive_rows, columns, components, mixed


def nonnegative_vector(chart, outcome):
    """Check the constructive specialization on an original rational chart."""
    positive_rows, columns, components, mixed = outcome
    x = chart.values
    y = [F(0)] * len(x)
    for block, chosen, kind in components:
        if not positive_rows.intersection(block):
            continue
        matrix = [[(1 if i == k else x[k][chosen[i]] / x[i][chosen[i]])
                   if i in chosen else int(i == k) for k in block] for i in block]
        if kind == 'critical':
            h, = kernel(matrix, len(block))
            if h[0] < 0:
                h = [-a for a in h]
        else:
            h = solve_equalities(matrix, [1] * len(block), len(block))
        assert min(h) > 0
        required = [F(0)]
        loc = dict(zip(block, h, strict=True))
        for j, (i, negative) in mixed.items():
            if i not in loc:
                continue
            slack = sum(x[k][j] * loc[k] for k in block)
            source = -sum(x[k][j] * y[k] for k in negative.difference(block))
            if slack > 0:
                required.append(source / slack)
            else:
                assert slack == source == 0
        factor = 1 + max(required)
        for i, value in loc.items():
            y[i] = value * factor
    tail = tuple(dot(y, column) for column in zip(*x))
    assert min((*y, *tail)) >= 0
    assert positive_rows == {i for i, a in enumerate(y) if a > 0}
    assert columns == {j for j, a in enumerate(tail) if a > 0}
    return (*y, *tail)


def restricted_rows(signs):
    removed = set()
    for column in zip(*signs):
        if min(column) < 0:
            removed.update([i for i, value in enumerate(column) if value > 0][1:])
    return set(range(len(signs))) - removed


def permanent_sides(mother, pivots):
    covered = {}
    for h in (1, -1):
        chart = SymbolicChart(mother, pivots, dual=(h < 0))
        outcome = classify(chart)
        if outcome is not None:
            same = chart.physical(*outcome[:2])
            return {i: h if i in same else -h for i in range(mother.size)}
        outcome = classify(chart, restricted_rows(chart.signs))
        if outcome is not None:
            for i in chart.physical(*outcome[:2]):
                assert covered.setdefault(i, h) == h
    return covered


def affine_fibre(rows, rhs, width, candidate):
    """Solve an original fibre of nullity at most one, or prove its infeasibility."""
    restricted = [[row[j] for j in candidate] for row in rows]
    n = len(candidate)
    independent = independent_rows(restricted)
    if n - len(independent) > 1:
        return None, None
    x = solve_equalities([restricted[i] for i in independent], [rhs[i] for i in independent], n)
    if any(dot(row, x) != b for row, b in zip(restricted, rhs, strict=True)):
        y = next(v for v in kernel(list(zip(*restricted)), len(rhs)) if dot(v, rhs))
        return None, tuple(-v for v in y) if dot(y, rhs) > 0 else tuple(y)

    basis = kernel(restricted, n)
    z = basis[0] if basis else [F(0)] * n
    neg = next((i for i, (a, d) in enumerate(zip(x, z, strict=True)) if a < 0 and not d), None)
    lower = max(((-a/d, i) for i, (a, d) in enumerate(zip(x, z, strict=True)) if d > 0), default=None)
    upper = min(((-a/d, i) for i, (a, d) in enumerate(zip(x, z, strict=True)) if d < 0), default=None)
    blocker = [F(0)] * n
    if neg is not None:
        blocker[neg] = 1
    elif lower is not None and upper is not None and lower[0] > upper[0]:
        i, j = lower[1], upper[1]
        blocker[i], blocker[j] = -z[j], z[i]
    if any(blocker):
        y = tuple(solve_equalities(list(zip(*restricted)), blocker, len(rhs)))
        assert all(dot(col, y) >= 0 for col in zip(*restricted)) and dot(rhs, y) < 0
        return None, y
    bound = lower if lower is not None else upper
    lam = bound[0] if bound is not None else F(0)
    vector = [F(0)] * width
    for j, a, d in zip(candidate, x, z, strict=True):
        vector[j] = a + lam * d
    assert min(vector) >= 0 and all(dot(row, vector) == b for row, b in zip(rows, rhs, strict=True))
    used = [col for a, col in zip(vector, zip(*rows), strict=True) if a]
    assert len(independent_rows(used)) == len(used)
    return tuple(vector), None


def support_rays(rows, width):
    """Independent, finite enumeration used only by the tests."""
    equations = kernel(rows, width)
    for size in range(1, len(equations) + 2):
        for columns in combinations(range(width), size):
            line = kernel([[row[j] for j in columns] for row in equations], size)
            if len(line) != 1 or not (all(a > 0 for a in line[0]) or all(a < 0 for a in line[0])):
                continue
            ray = [F(0)] * width
            for j, value in zip(columns, line[0], strict=True):
                ray[j] = abs(value)
            yield tuple(ray)


def original_system(rows):
    """Use the first basis coordinate as the homogeneous anchor."""
    original = list(zip(*rows))[1:]
    return System(tuple(tuple(-a for a in col[1:]) for col in original),
                  tuple(col[0] for col in original), len(rows) - 1)


def verify_graphs():
    results = Counter()
    fixtures = [
        [[1, -1, 1, -1, 0, 0, 0], [-1, 1, F(-1, 2), 1, 0, 0, 0],
         [0, 0, -3, 0, 1, 0, 0], [0, 0, 0, -4, 0, 1, 0]],
        [[1, -F(3, 2)], [-F(3, 2), 1]],
        [[1, -F(1, 4)], [-F(1, 3), 1]],
    ]
    for i, matrix in enumerate(fixtures):
        largest = max(abs(a) for row in matrix for a in row)
        values = [[F(a, 8 * largest) for a in row] for row in matrix]
        rows = unit_table(values)
        chart = ShadowChart(rows)
        _, _, pivots, _, _ = chart.reply((0,) * len(rows[0]))
        assert pivots == tuple(range(len(rows)))
        numeric = NumericChart(values)
        spectrum = classify(numeric)
        assert spectrum is not None
        ray = nonnegative_vector(numeric, spectrum)
        expected = {j for v in support_rays(rows, len(rows[0])) for j, a in enumerate(v) if a}
        assert {j for j, a in enumerate(ray) if a} == expected
        if i == 0:
            assert spectrum[:2] == ({0, 1, 2}, {2, 4})
        system = original_system(rows)
        if ray[0]:
            x = tuple(a/ray[0] for a in ray[1:len(rows)])
            assert all(dot(row, x) <= b for row, b in zip(system.matrix, system.rhs, strict=True))
            results['original_feasible'] += 1
        else:
            dual = next(v for v in support_rays(kernel(rows, len(rows[0])), len(rows[0])) if v[0])
            y = tuple(a/dual[0] for a in dual[1:])
            assert min(y) >= 0 and dot(y, system.rhs) == -1
            assert all(dot(y, col) == 0 for col in zip(*system.matrix))
            results['original_farkas'] += 1
        results['zero_price_charts'] += 1
    incomparable = [[1, 1, F(-1, 5), F(-1, 5)],
                    [F(-7, 10), F(-1, 5), 1, 0], [F(-1, 5), F(-7, 10), 0, 1]]
    incomparable = [[F(value, 8) for value in row] for row in incomparable]
    assert min(dot((1, 1, 1), column) for column in zip(*incomparable)) > 0
    bounds_chart = unit_table(incomparable)
    _, _, pivots, _, _ = ShadowChart(bounds_chart).reply((0,) * 7)
    assert pivots == (0, 1, 2)
    assert classify(NumericChart(incomparable)) is None
    opposite = NumericChart([[-value for value in col] for col in zip(*incomparable)])
    assert classify(opposite) is None
    partial = classify(opposite, restricted_rows(opposite.signs))
    assert partial is None or not any(partial[:2])
    rejected = original_system(bounds_chart)
    assert all(dot(row, (1, 1)) <= b for row, b in zip(rejected.matrix, rejected.rhs, strict=True))
    rng = Random(33)
    for _ in range(45):
        values = [[F(rng.randint(-6, 0), rng.randint(1, 8)) if i != j else F(1)
                   for j in range(3)] for i in range(3)]
        chart = NumericChart(values)
        outcome = classify(chart)
        assert outcome is not None
        vector = nonnegative_vector(chart, outcome)
        expected = {j for ray in support_rays(unit_table(values), 6) for j, a in enumerate(ray) if a}
        assert expected == {j for j, a in enumerate(vector) if a}
        results['random_supports'] += 1
    results['dominance_rejects_feasible'] = True
    return dict(results)


def verify_fibre_and_permanence():
    results = Counter()
    systems = (System(((1,), (-1,)), (1, 0), 1), System(((0,),), (F(3, 7),), 1),
               System(((0,),), (F(-5, 11),), 1))
    for number, system in enumerate(systems):
        rows, rhs, d = pair_data(system)
        table = PolynomialMother(duality_rows(rows, rhs, 2 * d), 2 * d)
        precision = (4 * 10**6 * table.size**3 - 1).bit_length()
        shift = 2 * parameters(table.size, precision).cutoff + 64
        chart, pivots, _, _, _, _, error = symbolic_chart(table, (0,) * table.size, shift)
        permanent = permanent_sides(table, pivots)
        actual = table.evaluate(F(2) ** -512)
        positive = {j for ray in support_rays(actual, table.size) for j, a in enumerate(ray) if a}
        assert all((i in positive) == (h > 0) for i, h in permanent.items())
        results['permanent_labels'] += len(permanent)
        results['symbolic_terminal_charts'] += 1
        if all(j in permanent for j in range(2*d)):
            support = tuple(j for j in range(2*d) if permanent[j] > 0)
            vector = support_solution(rows, rhs, 2*d, support)
            assert vector is not None
            original_certificate(system, vector)
            results['complete_symbolic_certificates'] += 1
        if number == 0:
            labels = exact_labels(chart, pivots, d*error)
            candidate = tuple(j for j in range(2*d) if labels[j] > 0)
            assert candidate == (0, 1, 2)
            assert support_solution(rows, rhs, 2*d, candidate) is None
            value, witness = affine_fibre(rows, rhs, 2*d, candidate)
            assert witness is None and original_certificate(system, value)[0] == 1
            results['nullity_one_certificate'] += 1
        if number == 1:
            _, separating = affine_fibre(rows, rhs, 2*d, (1, 2, 3))
            outside = [j for j, col in enumerate(zip(*rows)) if dot(col, separating) < 0]
            assert outside == [0]
            results['mandatory_from_singleton_cut'] += 1
    rejected, separating = affine_fibre(((1, 1),), (-1,), 2, (0, 1))
    assert rejected is None and separating == (1,)
    results['empty_interval_certificate'] += 1
    return dict(results)


def verify_frozen_goods():
    rng = Random(3300)
    for _ in range(870):
        width, radius, padding = 9, 101, 11
        sides = [rng.choice((-1, 1)) for _ in range(width)]
        prices = [rng.randint(-radius - padding, radius + padding) for _ in range(width)]
        frozen = {i for i in range(width) if rng.randrange(2)}
        extended = [sides[i]*(2*radius+padding+8) if i in frozen else value
                    for i, value in enumerate(prices)]
        for side in (-1, 1):
            values = {i: rng.randint(1, radius) - side*extended[i]
                      for i in range(width) if sides[i] == side}
            unseen = {i: value for i, value in values.items() if i not in frozen}
            if unseen:
                top = max(values.values())
                assert top == max(unseen.values())
                assert all(i not in frozen for i, value in values.items() if value >= top-2)
    return 870


def reduced_search_exponents():
    a, b = (phase_parameters(k)[0].exponent for k in (6, 5))
    records = {}
    for theta in (F(1, 2), F(9, 10)):
        mixed = strict_quota(a*theta)
        six = strict_quota(a*(theta - 1/b))
        assert mixed/a > theta and six/a + 1/b > theta
        records[str(theta)] = [decimal9(max(F(89, 4), 13 + mixed + FLOW_SLACK)),
                               decimal9(max(F(89, 4), 14 + six + FLOW_SLACK))]
    return records


if __name__ == '__main__':
    print(json.dumps({'graphs': verify_graphs(), 'original': verify_fibre_and_permanence(),
                      'reduced_search_exponents': reduced_search_exponents(),
                      'frozen_goods_cases': verify_frozen_goods()}, sort_keys=True))
