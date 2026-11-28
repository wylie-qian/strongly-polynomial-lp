"""Exact sign limits and few-exception recovery from an original basis chart."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'research' / 'stage16'))

from check_lp import kernel, solve_equalities
from research.stage25.calibration import scaled_log
from research.stage26.basis import ShadowChart
from research.stage32.recovery import System, dot
from research.stage33.recovery import NumericChart, classify, original_system, support_rays, unit_table


class DirectGridChart(ShadowChart):
    """Bounded-logarithm path with the original triangular and terminal steps."""

    def batch(self, rows):
        keys = {key for row in rows for key, _ in row.values()}
        keys.add(self.reference_key)
        for key in keys - self.decoded.keys():
            self.decoded[key] = F(scaled_log(abs(self.raw[key]), self.q), self.q)


def support(values):
    return {i for i, value in enumerate(values) if value > 0}


def actual_support(rows):
    return {i for ray in support_rays(rows, len(rows[0])) for i in support(ray)}


def sign_limits(values):
    """Find the universally positive and the possibly positive slots."""
    pos = [{i for i, a in enumerate(col) if a > 0} for col in zip(*values)]
    neg = [{i for i, a in enumerate(col) if a < 0} for col in zip(*values)]
    size = len(values)
    possible = set(range(size))
    while True:
        forced = set().union(*(n for p, n in zip(pos, neg, strict=True) if not p & possible))
        if not forced & possible:
            break
        possible.difference_update(forced)
    order, chosen = [], set()
    while True:
        unassigned = set().union(*(n for p, n in zip(pos, neg, strict=True) if not p & chosen))
        available = possible - chosen - unassigned
        if not available:
            break
        i = min(available)
        order.append(i)
        chosen.add(i)
    must = chosen | {size + j for j, p in enumerate(pos) if p & chosen}
    may = possible | {size + j for j, p in enumerate(pos) if p & possible}
    return must, may, tuple(order)


def ranked_vector(values, order):
    """Give earlier winning rows larger coefficients in the original chart."""
    nonzero = [abs(F(a)) for row in values for a in row if a]
    ratio = 1 + len(values) * max(nonzero, default=F(1)) / min(nonzero, default=F(1))
    coefficients = [F(0)] * len(values)
    for i, row in enumerate(order):
        coefficients[row] = ratio**(len(order) - 1 - i)
    tails = [dot(coefficients, col) for col in zip(*values)]
    assert min((*coefficients, *tails)) >= 0
    return tuple(coefficients + tails)


def one_defect(system):
    """Encode an original LP as a unit chart with one aggregated constraint."""
    n = system.variables
    base = 1 + 2*n
    slacks = [(b, *(-a for a in row), *row)
              for row, b in zip(system.matrix, system.rhs, strict=True)]
    positive = [tuple(max(a, 0) for a in row) for row in slacks]
    negative = [tuple(max(-a, 0) for a in row) for row in slacks]
    m = len(positive)
    tails = []
    for bank in (positive, negative):
        for i, row in enumerate(bank):
            tails.append(tuple(-a for a in row) + tuple(int(i == j) for j in range(m)))
    tails.append(tuple(sum(a) for a in zip(*positive)) + (-1,) * m)
    scales = tuple(F(1, 8 * (1 + max(map(abs, col)))) for col in tails)
    values = [[c[i] * a for c, a in zip(tails, scales, strict=True)]
              for i in range(base + m)]
    return values, scales


def generator_recovery(values, limit=3):
    """Keep an exact single-owner base and solve only its exceptional inequalities."""
    rank = len(values)
    columns = tuple(zip(*values))
    ownership = [[] for _ in values]
    exceptions = set()
    for j, column in enumerate(columns):
        positive = support(column)
        if any(a < 0 for a in column):
            if len(positive) > 1:
                exceptions.add(j)
            elif positive:
                i, = positive
                ownership[i].append(j)
    graph = NumericChart(values)
    chosen = {}
    for i, group in enumerate(ownership):
        if group:
            dominated = {j: {k for k in group if all(graph.compare(i, j, k, r) >= 0
                                                    for r in range(rank) if r != i)}
                         for j in group}
            choice = max(group, key=lambda j: len(dominated[j]))
            chosen[i] = choice
            exceptions.update(set(group) - dominated[choice])
    if len(exceptions) > limit:
        return None
    ordinary = [[a for j, a in enumerate(row) if j not in exceptions] for row in values]
    result = classify(NumericChart(ordinary))
    assert result is not None
    active = tuple(sorted(result[0]))
    if not active:
        return set(), [], tuple(sorted(exceptions))
    closed = {i for block, _, kind in result[2] for i in block
              if kind == 'critical' and i in active}
    anchors = {min(block) for block, _, kind in result[2]
               if kind == 'critical' and set(block) <= set(active)}
    matrix, rhs_units = [], []
    for i in active:
        if i in anchors or i not in chosen:
            matrix.append([F(int(j == i)) for j in active])
        else:
            matrix.append([F(values[j][chosen[i]]) for j in active])
        if i not in closed or i in anchors:
            rhs_units.append(i)

    generators = []
    for unit in rhs_units:
        coordinates = solve_equalities(matrix, [int(i == unit) for i in active], len(active))
        assert min(coordinates) >= 0
        x = [F(0)] * rank
        for i, coordinate in zip(active, coordinates, strict=True):
            x[i] = coordinate
        tails = [dot(x, col) for col in columns]
        assert all(a >= 0 for j, a in enumerate(tails) if j not in exceptions)
        generators.append(tuple(x + tails))

    cutoff = len(exceptions)
    equations = [[*(ray[rank+j] for ray in generators),
                  *(-int(i == k) for k in range(cutoff))]
                 for i, j in enumerate(sorted(exceptions))]
    width = len(generators) + cutoff
    rays = []
    for combination in support_rays(kernel(equations, width), width):
        v = tuple(dot(combination[:len(generators)], values_at_i) for values_at_i in zip(*generators))
        assert min(v) >= 0
        rays.append(v)
    return {i for v in rays for i in support(v)}, rays, tuple(sorted(exceptions))


def cyclic_chart(n, delta, ratio):
    values = [[F(0)] * n for _ in range(n)]
    for j in range(n):
        for step in (1, 2):
            values[(j+step) % n][j] = delta
        for step in (0, -1):
            values[(j+step) % n][j] = -ratio*delta
    return values


def cyclic_witness(values, side):
    """An extremal circuit with every second basis coordinate active."""
    n = len(values)
    x = [F(1, 4)**(i//2) if not i % 2 else F(0) for i in range(n)]
    if side > 0:
        return (*x, *(dot(x, c) for c in zip(*values)))
    return (*(-dot(x, c) for c in values), *x)


def verify_visible_slot(chart, dual, pivots, witness, target, side, prices, eps):
    width = len(witness)
    side_pivots = pivots if side > 0 else tuple(i for i in range(width) if i not in pivots)
    side_chart = chart if side > 0 else dual
    scaled = [v * F(2)**(-side*p) for v, p in zip(witness, prices, strict=True)]
    maximum = max(scaled)
    coefficients = [scaled[j]/maximum for j in side_pivots]
    trial = [dot(coefficients, c) for c in zip(*side_chart)]
    assert min(trial) >= -eps and max(trial) <= 2 and trial[target] >= F(1, 4)
    if side < 0:
        assert 2*width*eps < F(1, 16)
    for i in support(witness) - {target}:
        if side > 0:
            assert sum(abs(row[i]) for row in chart) < F(1, 4)
        else:
            row = chart[pivots.index(i)]
            assert row[i] == 1 and min(row) >= -eps and max(row) <= 2


def check_sign_patterns():
    rng = Random(341)
    count, ambiguous = 0, 0
    for _ in range(90):
        rows, cols = rng.randint(1, 4), rng.randint(1, 4)
        pattern = [[rng.choice((-1, 0, 1)) for _ in range(cols)] for _ in range(rows)]
        must, may, order = sign_limits(pattern)
        upper = [[F(1) if a > 0 else F(-1, rows+1) if a else F(0) for a in row] for row in pattern]
        lower = [[F(1) if a > 0 else F(-rows-1) if a else F(0) for a in row] for row in pattern]
        assert actual_support(unit_table(upper)) == may
        assert actual_support(unit_table(lower)) == must
        assert support(ranked_vector(lower, order)) == must
        assert support(ranked_vector(upper, order)) == must
        count += 1
        ambiguous += len(may - must)
    return {'patterns': count, 'ambiguous_slots': ambiguous}


def check_one_defect():
    counters = Counter()
    cases = [
        (System(((1,), (-1,)), (3, -1), 1), True),
        (System(((1,), (-1,)), (0, -1), 1), False),
        (System(((1, 1), (-1, -1)), (F(3, 7), F(-1, 11)), 2), True),
        (System(((1, 1), (-1, -1)), (F(1, 11), F(-3, 7)), 2), False),
    ]
    for system, feasible in cases:
        values, scales = one_defect(system)
        rank, n, m = len(values), system.variables, len(system.rhs)
        rows = unit_table(values)
        width = len(rows[0])
        _, _, pivots, _, _ = DirectGridChart(rows).reply((0,) * width)
        assert pivots == tuple(range(rank))
        for j, c in enumerate(tuple(zip(*values))[:-1]):
            assert support(c) == {1 + 2*n + j % m}
            assert all(a >= 0 for a in c[1+2*n:])
        side = rows if feasible else kernel(rows, width)
        ray = next(v for v in support_rays(side, width) if v[0] > 0)
        if feasible:
            x = tuple((ray[j+1] - ray[1+n+j])/ray[0] for j in range(n))
            assert all(dot(a, x) <= b for a, b in zip(system.matrix, system.rhs, strict=True))
            counters['original_feasible'] += 1
        else:
            mu = tuple(ray[rank+m+i]*scales[m+i] for i in range(m))
            assert min(mu) >= 0 and dot(mu, system.rhs) < 0
            assert all(dot(mu, col) == 0 for col in zip(*system.matrix))
            counters['original_farkas'] += 1
        counters['unit_zero_price_charts'] += 1
    return dict(counters)


def check_cyclic():
    report = Counter()
    delta = F(2)**-72
    for n in (4, 6, 8, 10):
        worlds = (cyclic_chart(n, delta, F(1, 4)), cyclic_chart(n, delta, F(4)))
        charts = []
        for h, values in zip((1, -1), worlds, strict=True):
            rows = unit_table(values)
            observer = DirectGridChart(rows)
            short, dual, pivots, _, _ = observer.reply((0,) * (2*n))
            charts.append((short, dual, pivots))
            assert pivots == tuple(range(n))
            assert not any(row[n+j] for row in short for j in range(n))
            must, may, _ = sign_limits(values)
            assert not must and may == set(range(2*n))
            assert classify(NumericChart(values)) is None
            complement = [[-a for a in col] for col in zip(*values)]
            assert classify(NumericChart(complement)) is None
            positive_witness = ((1,) * n + tuple(sum(col) for col in zip(*values)) if h > 0
                                else tuple(-sum(row) for row in values) + (1,) * n)
            assert min(positive_witness) > 0

            witness = cyclic_witness(values, h)
            assert min(witness) >= 0 and len(support(witness)) == n//2 + 2 and witness[0] > 0
            span = rows if h > 0 else kernel(rows, 2*n)
            equations = kernel(span, 2*n)
            cut = sorted(support(witness))
            sub = [[row[j] for j in cut] for row in equations]
            assert len(kernel(sub, len(cut))) == 1
            assert all(dot(row, witness) == 0 for row in equations)
            original = original_system(rows)
            if h > 0:
                x = tuple(a/witness[0] for a in witness[1:n])
                assert all(dot(a, x) <= b for a, b in zip(original.matrix, original.rhs, strict=True))
            else:
                y = tuple(a/witness[0] for a in witness[1:])
                assert min(y) >= 0 and dot(y, original.rhs) == -1
                assert all(dot(y, col) == 0 for col in zip(*original.matrix))
            if n == 6:
                for j in sorted(support(witness)):
                    p = tuple(-h*(2048 if i == j else 4096 if not a else 0)
                              for i, a in enumerate(witness))
                    short, dual, pivots, _, _ = observer.reply(p)
                    verify_visible_slot(short, dual, pivots, witness, j, h, p, observer.eps)
                    report['isolated_visibility_quotes'] += 1
            report['original_cyclic_certificates'] += 1
        assert charts[0] == charts[1]
        report['identical_short_chart_pairs'] += 1
    return dict(report)


def check_generators():
    rng = Random(342)
    fixtures = [
        [[1, 0, F(-1, 2), 1, 1], [F(-1, 2), 1, 0, 1, -1], [0, F(-1, 2), 1, -1, 1]],
        [[1, 0, -1, 1, 1], [-1, 1, 0, 1, -2], [0, -1, 1, -2, 1]],
        [[1, 0, -1, 1, 1], [-1, 1, 0, 1, -1], [0, -1, 1, -3, 1]],
    ]
    for _ in range(27):
        values = [[F(1) if i == j else F(-rng.randrange(4), 3) for j in range(3)]
                  for i in range(3)]
        for row, tail in zip(values, ((1, 1), (1, -1), (-rng.randrange(1, 5), 1)), strict=True):
            row.extend(tail)
        fixtures.append(values)
    counters = Counter()
    for i, values in enumerate(fixtures):
        delta = F(2)**(-161 if i == 1 else -6)
        original = [[a*delta for a in row] for row in values]
        rows = unit_table(original)
        if i < 3:
            reply = DirectGridChart(rows).reply((0,) * len(rows[0]))
            assert reply[2] == (0, 1, 2)
        assert classify(NumericChart(original)) is None
        result = generator_recovery(original)
        assert result is not None and len(result[2]) == 2
        positive, rays, _ = result
        assert positive == actual_support(rows)
        if i < 3:
            system = original_system(rows)
            if 0 in positive:
                ray = next(v for v in rays if v[0])
                x = tuple(a/ray[0] for a in ray[1:3])
                assert all(dot(a, x) <= b for a, b in zip(system.matrix, system.rhs, strict=True))
                counters['original_feasible'] += 1
            else:
                ray = next(v for v in support_rays(kernel(rows, len(rows[0])), len(rows[0])) if v[0])
                y = tuple(a/ray[0] for a in ray[1:])
                assert min(y) >= 0 and dot(y, system.rhs) == -1
                assert all(dot(y, col) == 0 for col in zip(*system.matrix))
                counters['original_farkas'] += 1
        counters['few_exception_charts'] += 1
    three = [[F(a)*F(2)**-71 for a in row] for row in
             ((1, 0, -F(1, 2), 1, 1, -1), (-F(1, 2), 1, 0, 1, -1, 1),
              (0, -F(1, 2), 1, -1, 1, 1))]
    rows = unit_table(three)
    assert DirectGridChart(rows).reply((0,) * len(rows[0]))[2] == (0, 1, 2)
    assert generator_recovery(three, limit=2) is None
    possible, rays, exceptions = generator_recovery(three)
    assert len(exceptions) == 3 and possible == actual_support(rows)
    recovered = next(v for v in rays if v[0])
    system = original_system(rows)
    point = tuple(v/recovered[0] for v in recovered[1:3])
    assert all(dot(a, point) <= b for a, b in zip(system.matrix, system.rhs, strict=True))
    counters['three_exception_chart'] += 1
    return dict(counters)


if __name__ == '__main__':
    print(json.dumps({'sign_limits': check_sign_patterns(), 'one_defect': check_one_defect(),
                      'cyclic': check_cyclic(), 'generators': check_generators()}, sort_keys=True))
