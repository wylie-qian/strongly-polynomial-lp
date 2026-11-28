"""Exact reference checks for shorter mother weights and their online interface."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage15.block_intervals import solve_square
from research.stage17.check_compress import dot, lll, nearest, one
from research.stage26.basis import ShadowChart, check_chart, exact_labels, pow2
from research.stage26.geometry import determinant
from research.stage27.decoder import separating_modulus
from research.stage28.epoch import Restart, bounded_log_floor


def sign(value):
    return (value > 0) - (value < 0)


def bounded_vectors(dimension, radius):
    if dimension == 0:
        yield ()
        return
    for first in range(-radius, radius + 1):
        for rest in bounded_vectors(dimension - 1, radius - abs(first)):
            yield first, *rest


def power_product(values, coefficients):
    return prod(value ** exponent for value, exponent in zip(values, coefficients, strict=True))


def type_vertex(values, radius):
    """Enumerate a small affine cell, then find a vertex by exact row generation."""
    dimension = len(values) + 1
    homogeneous = (*values, F(2))
    inequalities = {}
    for row in bounded_vectors(dimension, radius):
        if not any(row) or gcd(*row) != 1:
            continue
        direction = sign(power_product(homogeneous, row) - 1)
        normal = tuple((direction or 1) * a for a in row)
        inequalities[normal] = abs(direction)
    active = [row for row in inequalities if sum(map(abs, row)) == 1]
    while True:
        best = None
        for rows in combinations(active, dimension):
            vertex = solve_square(rows, [inequalities[row] for row in rows])
            if vertex is None or any(dot(row, vertex) < inequalities[row] for row in active):
                continue
            candidate = sum(map(abs, vertex)), tuple(vertex)
            if best is None or candidate < best:
                best = candidate
        assert best is not None
        point = best[1]
        gap, row = max((rhs - dot(row, point), row) for row, rhs in inequalities.items())
        if gap <= 0:
            break
        active.append(row)
    denominator = lcm(*(x.denominator for x in point))
    integer = tuple(int(denominator * x) for x in point)
    assert max(map(abs, integer)) <= (radius + 1) ** dimension and integer[-1] > 0
    return tuple(F(v, integer[-1]) for v in integer[:-1]), integer


class SignedTable:
    """Small exact implementation of the exponential per-period construction."""

    def __init__(self, q, budget):
        self.q = q
        self.budget = budget
        self.anchors = ()
        self.rebuild()

    def rebuild(self):
        count = len(self.anchors)
        self.radius = self.q * self.budget * (count + 4)
        self.weights, self.integer = type_vertex(self.anchors, self.radius)
        self.table = sorted((power_product(self.anchors, digits), digits)
                            for digits in product((-1, 0, 1), repeat=count))

    def relation(self, value):
        # Only one predecessor and one successor are needed for a closed log band.
        low, high = 0, len(self.table)
        while low < high:
            middle = (low + high) // 2
            if self.table[middle][0] < value:
                low = middle + 1
            else:
                high = middle
        for index in (low, low - 1):
            if 0 <= index < len(self.table):
                base, digits = self.table[index]
                grid = bounded_log_floor(value / base, self.q, 2)
                if grid is not None:
                    return digits, grid
        return None

    def decode(self, value):
        if value in self.anchors:
            return self.weights[self.anchors.index(value)]
        cert = self.relation(value)
        if cert is None:
            return None
        digits, grid = cert
        return dot(self.weights, digits) + F(grid, self.q)

    def learn(self, value):
        assert self.relation(value) is None
        self.anchors += (value,)
        self.rebuild()


def check_signed_table():
    q, budget = 2, 2
    values = tuple(pow2(v) for v in (48, 300))
    as_columns = [(F(1), F(0)), (F(0), F(1))] + [(v, F(1)) for v in values]
    anchors = [abs(determinant(list(zip(as_columns[1], col)))) for col in as_columns[2:]]
    assert anchors == list(values)
    engine = SignedTable(q, budget)
    for anchor in anchors:
        assert engine.decode(anchor) is None
        engine.learn(anchor)
    assert engine.weights[0] != 48 and engine.weights[1] != 300
    type_checks = 0
    for vector in bounded_vectors(3, engine.radius):
        assert sign(dot(vector, (*engine.weights, 1))) == sign(dot(vector, (48, 300, 1)))
        type_checks += 1

    accepted = []
    for digits, offset in product(product((-1, 0, 1), repeat=2), (F(1, 4), F(2, 3), F(3, 2), F(4))):
        value = power_product(anchors, digits) * offset
        relation = engine.relation(value)
        assert relation is not None
        chosen, grid = relation
        base = power_product(anchors, chosen)
        assert F(1, 4) <= value / base <= 4
        assert pow2(grid) <= (value / base) ** q < pow2(grid + 1)
        comparison = dot(chosen, (48, 300)) + F(grid, q)
        proxy = engine.decode(value)
        assert proxy == engine.decode(value)
        accepted.append((comparison, proxy))
    assert engine.decode(pow2(100)) is None
    joint = 0
    for (left, a), (right, b) in product(accepted, repeat=2):
        checks = ((-left, -a), (left - right, a - b), (left + right, a + b))
        assert all(sign(x) == sign(y) for x, y in checks)
        joint += len(checks)
    return {'anchor_affine_tests': type_checks, 'signed_requests': len(accepted),
            'joint_tests': joint, 'old_anchors': [48, 300],
            'short_integer_homogeneous': engine.integer}


class SignedTableChart(ShadowChart):
    def __init__(self, rows):
        super().__init__(rows, (0, 1))
        self.table = SignedTable(q=1, budget=2)

    def batch(self, rows):
        keys = dict.fromkeys([self.reference_key, *(key for row in rows for key, _ in row.values())])
        for key in keys:
            if key in self.decoded:
                continue
            value = abs(self.raw[key])
            answer = self.table.decode(value)
            if answer is None:
                self.table.learn(value)
                self.learned.append(key)
                self.decoded = {}
                raise Restart
            self.decoded[key] = answer


def check_actual_charts():
    cases = []
    for polarity in (1, -1):
        last = polarity * pow2(-28)
        rows = ((1, 0, 1, 0, last), (0, 1, 0, pow2(-99), 0))
        chart = SignedTableChart(rows)
        rejected = 0

        def answer(prices):
            nonlocal rejected
            while True:
                try:
                    reply = chart.reply(prices)
                except Restart:
                    rejected += 1
                    continue
                check_chart(chart, reply, chart.scales)
                return reply, exact_labels(reply[0], reply[2], chart.eps)

        answer((0,) * 5)
        ranked = chart.decoded[1, 4] - chart.decoded[0, 1]
        price = (0, 0, 0, 0, ranked)
        reply, labels = answer(price)
        assert answer(price) == (reply, labels) and labels[-1] == polarity
        assert rejected == 2
        a = [-x for x in rows[1][:-1]]
        b = [F(x) / last for x in rows[0][:-1]]
        if polarity > 0:
            assert all(ai <= bi for ai, bi in zip(a, b, strict=True))
        else:
            assert a[0] == 0 and b[0] < 0
        cases.append({'side': polarity, 'learning_restarts': rejected,
                      'same_price_replay': True, 'target_price': int(ranked)})
    return cases


def dual_basis(rows):
    gram = [[dot(row, other) for other in rows] for row in rows]
    duals = []
    for i in range(len(rows)):
        coefficients = solve_square(gram, one(i, len(rows)))
        assert coefficients is not None
        duals.append(tuple(dot(coefficients, column) for column in zip(*rows)))
    return duals


def seysen_cap(rows, duals):
    square = max(dot(b, b) * dot(d, d) for b, d in zip(rows, duals, strict=True))
    root = isqrt(square.numerator // square.denominator)
    return root + (root * root < square)


def check_dual_basis():
    counts = Counter()
    for rows in (((1, 0, 0), (1, 2, 0), (0, 0, 51)),
                 ((2, 1, 1), (1, 3, 0)), ((1, 1, 1, 1), (2, -1, 0, 2), (-1, 2, 3, 1))):
        duals = dual_basis(rows)
        gamma = seysen_cap(rows, duals)
        for coeff in product(range(-3, 4), repeat=len(rows)):
            reference = tuple(dot(coeff, column) for column in zip(*rows))
            assert tuple(dot(reference, d) for d in duals) == coeff
            if dot(reference, reference) <= 25:
                assert all(a == 0 for a, b in zip(coeff, rows, strict=True)
                           if dot(b, b) > (5*gamma)**2)
                counts['short_vector_support_tests'] += 1
            target = tuple(a + F((-1)**i, i+3) for i, a in enumerate(reference))
            solution = tuple(nearest(dot(target, dual)) for dual in duals)
            point = tuple(dot(solution, column) for column in zip(*rows))
            residual = [a-b for a, b in zip(target, point, strict=True)]
            error = [a-b for a, b in zip(target, reference, strict=True)]
            factor = len(rows) * gamma + (len(rows) < len(rows[0]))
            assert dot(residual, residual) <= factor**2 * dot(error, error)
            counts['rounding_error_tests'] += 1
    return counts


def check_modular_rounding():
    anchor, q = (93, -211, 544), 4
    a = (*anchor, 1)
    size = len(a) + 1
    # These small cases use LLL with its own conservative dual-norm bound.
    gamma_bound = 4 ** (size + 1)
    width = 16 * size * (q + 1) * gamma_bound
    modulus = separating_modulus(a, 2 * len(a) * width).value
    sigma = 2 * width + 1
    rows, _ = lll([(*one(i, len(a)), sigma * (value % modulus)) for i, value in enumerate(a)]
                  + [(0,) * len(a) + (sigma * modulus,)])
    duals = dual_basis(rows)
    gamma = seysen_cap(rows, duals)
    assert gamma <= gamma_bound
    count = 0
    for signed, error in product(product((-1, 0, 1), repeat=len(anchor)), range(-3*q, 3*q+1)):
        target = dot(signed, anchor) + error
        y = sigma * (target % modulus)
        coordinates = [nearest(y * dual[-1]) for dual in duals]
        candidate = [dot(coordinates, col) for col in zip(*rows)]
        assert candidate[-1] == y
        residual = [(v+width) % sigma - width for v in candidate[:-1]]
        assert residual == candidate[:-1] and dot(residual, a) == target
        count += 1
    return {'verified_targets': count, 'certified_modulus_bits': modulus.bit_length(),
            'observed_basis_bound': gamma}


def packed_subset_sum(entries, target):
    """Encode bounded integer tests of a pair of dissociated weight vectors."""
    count = len(entries)
    radius = 2 * count + 3
    base = 1 + 2 * radius * max(*entries, target, 2)
    weights = []
    for i, value in enumerate(entries):
        a, b = base**(2*i+1), base**(2*i+2)
        weights.extend((value+2*a+b, a, b))
    dummy = base**(2*count+1)
    offset = -target - sum(base**j for j in range(1, 2*count+1)) - 2*dummy
    pack = radius + 4
    original = tuple(pack*x for x in (*weights, dummy, offset))
    perturbed = (*original[:-1], original[-1] + 1)
    return original, perturbed, radius


def check_type_verification():
    results = []
    for target, count in ((3, 2), (4, 0)):
        left, right, radius = packed_subset_sum((2, 3), target)
        for w in (left, right):
            assert min(abs(dot(row, w)) for row in product((-1, 0, 1), repeat=len(w))
                       if any(row)) > 2
        witnesses = 0
        scanned = 0
        for last in range(1, radius+1):
            for part in bounded_vectors(len(left)-1, radius-last):
                row = (*part, last)
                if sign(dot(row, left)) != sign(dot(row, right)):
                    assert dot(row, left) == 0 and last == 1
                    witnesses += 2
                scanned += 1
        assert witnesses == count
        results.append({'target': target, 'signed_type_witnesses': witnesses,
                        'nonzero_last_tests_up_to_sign': scanned})
    return results


def checks():
    return {'type_vertex': check_signed_table(), 'actual_charts': check_actual_charts(),
            'dual_basis': check_dual_basis(), 'modular_rounding': check_modular_rounding(),
            'type_verification': check_type_verification()}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
