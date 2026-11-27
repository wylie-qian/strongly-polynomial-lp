"""Exact checks of batched mother-minor decoding and the paired LP chart."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, factorial, prod
from pathlib import Path
from random import Random
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage15.block_intervals import solve_square
from research.stage15.check_cactus import basis_tableau, determinant
from research.stage16.check_basis import precision
from research.stage17.check_compress import bounded_signs, dot
from research.stage17.real_trace import Restart, dyadic_log, pow2, signed
from research.stage21.check_calibration_digits import Result, direct_power
from research.stage24.calibration import Certificate, PowerTable, ProjectionAnswers


def square_product(left, right):
    """Strassen over integers, also used to check the rectangular block assembly."""
    size = len(left)
    if size == 1:
        return [[left[0][0] * right[0][0]]]
    half = size // 2

    def split(matrix):
        return ([row[:half] for row in matrix[:half]],
                [row[half:] for row in matrix[:half]],
                [row[:half] for row in matrix[half:]],
                [row[half:] for row in matrix[half:]])

    def add(a, b, sign=1):
        return [[x + sign*y for x, y in zip(row_a, row_b, strict=True)]
                for row_a, row_b in zip(a, b, strict=True)]

    a, b, c, d = split(left)
    e, f, g, h = split(right)
    p = square_product(add(a, d), add(e, h))
    q = square_product(add(c, d), e)
    r = square_product(a, add(f, h, -1))
    s = square_product(d, add(g, e, -1))
    t = square_product(add(a, b), h)
    u = square_product(add(c, a, -1), add(e, f))
    v = square_product(add(b, d, -1), add(g, h))
    top_left = add(add(add(p, s), t, -1), v)
    top_right = add(r, t)
    bottom_left = add(q, s)
    bottom_right = add(add(add(p, q, -1), r), u)
    return ([a+b for a, b in zip(top_left, top_right, strict=True)]
            + [a+b for a, b in zip(bottom_left, bottom_right, strict=True)])


def rectangular_product(left, right):
    rows, shared, columns = len(left), len(right), len(right[0])
    side = 1 << (min(rows, shared, columns)-1).bit_length()
    result = [[0]*columns for _ in range(rows)]

    def block(matrix, row, column, height, width):
        return [[matrix[i][j] if i < height and j < width else 0
                 for j in range(column, column+side)]
                for i in range(row, row+side)]

    for i, j, k in product(range(0, rows, side), range(0, columns, side),
                           range(0, shared, side)):
        part = square_product(block(left, i, k, rows, shared),
                              block(right, k, j, shared, columns))
        for ii in range(min(side, rows-i)):
            for jj in range(min(side, columns-j)):
                result[i+ii][j+jj] += part[ii][jj]
    return result


def limbs(value, width, count):
    data = abs(value).to_bytes(width*count, "little")
    return [int.from_bytes(data[i:i+width], "little") for i in range(0, len(data), width)]


def join_limbs(digits, width):
    base = 1 << (8*width)
    data = bytearray()
    carry = 0
    for digit in digits:
        carry, limb = divmod(carry+digit, base)
        data.extend(limb.to_bytes(width, "little"))
    return carry * (1 << (8*len(data))) + int.from_bytes(data, "little")


class LimbProjection:
    def __init__(self, engine, target_bits):
        self.engine = engine
        self.size = len(engine.weights)
        self.width = (max((2*engine.bound+1).bit_length(), (64*(target_bits+9)).bit_length())+7)//8
        bits = 8*self.width
        self.base = 1 << bits
        self.depth = (target_bits+6+bits-1)//bits
        self.count = self.depth+1
        self.scale = self.base**self.depth
        self.scaled = tuple((a*self.scale)//engine.denominator for a in engine.numerators)
        self.projection_limbs = [limbs(x, self.width, self.count) for x in self.scaled]
        self.change_of_basis = [list(column) for column in zip(*[
            tuple((x//engine.q) % self.base for x in row[:-1]) for row in engine.lattice
        ])]
        weights = [[signed(x)*digit for digit in limbs(x, self.width, self.count)]
                   for x in engine.weights]
        self.weight_limbs = [list(row) for row in zip(*weights)]

    def rounded_mod(self, targets):
        target_columns = [limbs(t, self.width, self.count) for t in targets]
        coefficients = []
        for diagonal in range(self.depth-2, self.depth+1):
            right = [
                [column[diagonal-i] if 0 <= diagonal-i < self.count else 0
                 for column in target_columns]
                for i in range(self.count)
            ]
            coefficients.append(rectangular_product(self.projection_limbs, right))
        low, middle, high = coefficients
        base_squared = self.base*self.base
        return [
            [(signed(a)*signed(t)*(low[j][i]+self.base*middle[j][i]+base_squared*high[j][i])
              + base_squared//2)//base_squared % self.base for i, t in enumerate(targets)]
            for j, a in enumerate(self.scaled)
        ]

    def certificates(self, targets):
        q, bound = self.engine.q, self.engine.bound
        if not targets:
            return []
        if not self.size:
            return [Certificate((), F(t, q)) if abs(t) <= q*bound else None for t in targets]
        projected = self.rounded_mod(targets)
        lifted = rectangular_product(self.change_of_basis, projected)
        for row in lifted:
            for j, value in enumerate(row):
                row[j] = (value+self.base//2) % self.base-self.base//2
        wide_inner_products = rectangular_product(self.weight_limbs, lifted)
        result = []
        for t, c, residual_digits in zip(targets, zip(*lifted), zip(*wide_inner_products), strict=True):
            residual = F(t-join_limbs(residual_digits, self.width), q)
            if abs(residual) <= bound and all(abs(x) <= bound for x in c):
                result.append(Certificate(c, residual))
            else:
                result.append(None)
        return result


class IncrementalPowers:
    def __init__(self, factors, scales, cap, tolerance, grid_bound):
        self.factors = factors
        self.denominator = prod(factors)
        self.scales = tuple(PowerTable(scale, cap) for scale in scales)
        self.cap = cap
        self.tolerance = tolerance
        self.grid = PowerTable(F(2)**self.denominator, grid_bound)

    def decode(self, target):
        remainder = target
        digits = []
        for factor, table in zip(self.factors, self.scales, strict=True):
            remainder **= factor
            negative = remainder < 1
            mag = 1/remainder if negative else remainder
            k, residual = table.capped_floor(mag)
            if residual**self.tolerance > table.base:
                if k == table.cap or (table.base/residual)**self.tolerance > table.base:
                    return Result(tuple(digits), "digit rejection")
                k += 1
                residual /= table.base
            digits.append(-k if negative else k)
            remainder = 1/residual if negative else residual
        negative = remainder < 1
        magnitude = 1/remainder if negative else remainder
        if magnitude > self.grid.at_cap:
            return Result(tuple(digits), "terminal rejection")
        k, residual = self.grid.capped_floor(magnitude)
        return Result(tuple(digits), "success", -k-(residual != 1) if negative else k)


def evaluate_digits(digits, base):
    """Compose fixed-radix signed digits in a balanced evaluation tree."""
    def visit(start, stop):
        if start == stop:
            return 0, 1
        if stop-start == 1:
            return digits[start], base
        middle = (start+stop)//2
        a, x = visit(start, middle)
        b, y = visit(middle, stop)
        return a*y+b, x*y

    return visit(0, len(digits))[0]


@cache
def ln_series(x, terms):
    a = 1-1/x
    return sum((a**j/j for j in range(1, terms+1)), F(0))


def scaled_log(magnitude, q):
    """Exact-grid log approximation for the bounded-log rational cases."""
    exponent = dyadic_log(magnitude)
    if exponent is not None:
        return q*exponent
    negative = magnitude < 1
    z = 1/magnitude if negative else magnitude
    a, b = z.as_integer_ratio()
    exponent = a.bit_length()-b.bit_length()
    if z < pow2(exponent):
        exponent -= 1
    unit = z/pow2(exponent)
    terms = q.bit_length()+6
    numerator = (q*(exponent+ln_series(unit, terms)/ln_series(F(2), terms)) + F(1, 2))//1
    return -numerator if negative else numerator


@cache
def short_pow2(value, cutoff):
    if value < -cutoff:
        return F(0)
    integer = value//1
    if integer == value:
        return pow2(integer)
    terms = cutoff+10
    argument = (value-integer)*ln_series(F(2), terms)
    approximate = pow2(integer)*sum((argument**j/factorial(j) for j in range(terms)), F(0))
    grid = pow2(-cutoff)
    return grid*((approximate/grid+F(1, 2))//1)


def sign_permutation(indices):
    return (-1)**sum(a > b for i, a in enumerate(indices) for b in indices[i+1:])


class ColdMotherChart:
    """All-small branch on exact rational LPs; each batch knows its whole stencil."""

    def __init__(self, rows, original_basis=None):
        self.rows = [tuple(map(F, row)) for row in rows]
        self.rank, self.n = len(rows), len(rows[0])
        self.raw = {}
        self.proxies = {}
        self.decoded = {}
        self.learned = []
        self.counters = Counter()
        self.last_stencil = None
        self.original_basis = (tuple(original_basis) if original_basis is not None else next(
            k for k in combinations(range(self.n), self.rank) if self.minor(k)
        ))
        self.reference_key = tuple(sorted(self.original_basis))
        self.eps, self.error, grid = precision(self.n)
        self.cutoff = -dyadic_log(grid)
        d = 2*self.n
        size = ((d+1)**(7*d*d+8)-1).bit_length()+1
        k = (2*self.n*(self.cutoff+5)*(1 << self.cutoff)-1).bit_length()
        self.q = 1 << ((4*size*(1 << k)-1).bit_length())
        ac = (1 << k)*(size+4)*self.q
        self.type_budget = (size+1)*ac**(size+1)
        self.engine = ProjectionAnswers((), self.q, self.type_budget)
        self.target_bits = self.q.bit_length()+1024
        self.projector = LimbProjection(self.engine, self.target_bits)
        self.original_chart = basis_tableau(self.rows, self.original_basis)

    def minor(self, basis):
        if len(set(basis)) < len(basis):
            return F(0)
        key = tuple(sorted(basis))
        if key not in self.raw:
            self.raw[key] = determinant([[row[i] for i in key] for row in self.rows])
        return sign_permutation(basis)*self.raw[key]

    def cofactor_row(self, fixed, rank):
        anchors = self.original_basis[rank:]
        divisor = self.minor(self.original_basis)
        result = {}
        for slot in range(self.n):
            basis = (*fixed, slot, *anchors)
            value = self.minor(basis)/divisor
            assert value == determinant([[row[j] for j in (*fixed, slot)]
                                         for row in self.original_chart[:rank]])
            if value:
                result[slot] = (tuple(sorted(basis)), signed(value))
        return result

    def batch(self, rows):
        flat = [self.reference_key]
        flat.extend(key for row in rows for key, _ in row.values())
        keys = tuple(dict.fromkeys(flat))
        missing = [key for key in keys if key not in self.decoded]
        self.counters["batches"] += 1
        self.counters["cache_hits"] += len(keys)-len(missing)
        self.counters["max_batch"] = max(self.counters["max_batch"], len(missing))
        for key in missing:
            if key not in self.proxies:
                self.proxies[key] = scaled_log(abs(self.raw[key]), self.q)
        targets = [self.proxies[key] for key in missing]
        certs = self.projector.certificates(targets)
        for key, target, cert in zip(missing, targets, certs, strict=True):
            self.counters["mother_decodes"] += 1
            if cert is None:
                assert key not in self.learned
                assert all(abs(target-dot(s, self.engine.weights)) > 2*self.q
                           for s in product((-1, 0, 1), repeat=len(self.learned)))
                self.learned.append(key)
                self.counters["restarts"] += 1
                self.engine = ProjectionAnswers(tuple(F(self.proxies[k], self.q) for k in self.learned),
                                                self.q, self.type_budget)
                self.projector = LimbProjection(self.engine, self.target_bits)
                self.decoded = {k: v for k, v in zip(self.learned, self.engine.new, strict=True)}
                self.last_stencil = None
                raise Restart
            assert dot(cert.coefficients, self.engine.weights)+self.q*cert.residual == target
            self.decoded[key] = dot(cert.coefficients, self.engine.new)+cert.residual

    def scores(self, row, price):
        offset = self.decoded[self.reference_key]
        return {s: self.decoded[key]-offset-price[s] for s, (key, _) in row.items()}

    def inspect_stencil(self, rows, pivots, price):
        table = []
        for i, row in enumerate(rows):
            score = self.scores(row, price)
            top = max(score, key=score.get)
            anchor = pivots[i]
            if score[top]-score[anchor] > 1:
                return (i, top), None
            denominator = row[anchor][1]*short_pow2(score[anchor]-score[top], self.cutoff)
            table.append(tuple(row[s][1]*short_pow2(score[s]-score[top], self.cutoff)/denominator
                               if s in row else F(0) for s in range(self.n)))
        return None, table

    def dual_chart(self, table, pivots):
        dual = []
        for s in range(self.n):
            if s not in pivots:
                row = [F(int(j == s)) for j in range(self.n)]
                for i, j in enumerate(pivots):
                    row[j] = -table[i][s]
                dual.append(tuple(row))
        assert all(dot(a, b) == 0 for a in table for b in dual)
        assert all(row[j] == int(i == k) for i, row in enumerate(table)
                   for k, j in enumerate(pivots))
        return dual

    def cached_reply(self, price):
        if self.last_stencil is None:
            return None
        rows, pivots = self.last_stencil
        exchange, table = self.inspect_stencil(rows, pivots, price)
        if exchange is None:
            return table, self.dual_chart(table, pivots), pivots
        return None

    def reply(self, price):
        pivots = []
        for rank in range(1, self.rank+1):
            row = self.cofactor_row(pivots, rank)
            self.batch((row,))
            score = self.scores(row, price)
            pivots.append(max(score, key=score.get))
        initial = tuple(pivots)
        exchanges = 0
        self.scan_bases = []
        while True:
            self.scan_bases.append(tuple(pivots))
            rows = [self.cofactor_row(pivots[:i]+pivots[i+1:], self.rank)
                    for i in range(self.rank)]
            self.batch(rows)
            exchange, table = self.inspect_stencil(rows, pivots, price)
            if exchange is None:
                terminal = tuple(pivots)
                self.last_stencil = (rows, terminal)
                return table, self.dual_chart(table, terminal), terminal, initial, exchanges
            row, column = exchange
            pivots[row] = column
            exchanges += 1


def exact_labels(chart, pivots, epsilon):
    columns = list(zip(*chart))
    inequalities = [(tuple(c), F(1 if s in pivots else 2)) for s, c in enumerate(columns)]
    inequalities += [(tuple(-a for a in c), epsilon) for c in columns]
    inequalities = list(dict.fromkeys((c,b) for c,b in inequalities if any(c)))
    labels = [-1]*len(columns)
    for chosen in combinations(inequalities, len(chart)):
        xi = solve_square([c for c,_ in chosen], [b for _,b in chosen])
        if xi is not None and all(dot(c,xi) <= b for c,b in inequalities):
            for i, c in enumerate(columns):
                if dot(c, xi) >= F(1, 4):
                    labels[i] = 1
    return tuple(labels)


def check_powers():
    kinds = Counter()
    two = F(2)
    for factors, scales, cap, bound in product(
        ((), (2,), (2, 3), (3, 1)), (F(3), two**4), (0, 1, 3), (0, 4)
    ):
        prefix_denominators = [prod(factors[:i+1]) for i in range(len(factors))]
        selected = tuple(scales**(i+1) for i in range(len(factors)))
        engine = IncrementalPowers(factors, selected, cap, 7, bound)
        reference_scales = [s**(engine.denominator//q)
                            for s, q in zip(selected, prefix_denominators, strict=True)]
        for a,b in product(range(1, 9), repeat=2):
            target = F(a, b)
            answer = engine.decode(target)
            assert answer == direct_power(target**engine.denominator, reference_scales,
                                          cap, 7, two**engine.denominator, bound)
            kinds[answer.kind] += 1
            digits = (*answer.digits, answer.grid_numerator or 0)
            assert evaluate_digits(digits, 5) == sum(x*5**i for i,x in enumerate(reversed(digits)))
    assert len(kinds) == 3
    return dict(kinds)


def check_projection():
    rng = Random(26)
    for a, b, c in ((1, 8, 3), (4, 9, 6), (6, 4, 7), (13, 11, 10)):
        left = [[rng.getrandbits(44)*rng.choice((-1, 1)) for _ in range(b)] for _ in range(a)]
        right = [[rng.getrandbits(70)*rng.choice((-1, 1)) for _ in range(c)] for _ in range(b)]
        assert rectangular_product(left, right) == [[dot(row, col) for col in zip(*right)] for row in left]
    cases = (
        (), (F(1),), (F(2**381+1, 8), F(-2**380+2, 8)),
        (F(2**340, 8), F(-2**341+27, 8), F(2**342-91, 8)),
        tuple(F(rng.randrange(-2**360, 2**360), 8) for _ in range(4)),
    )
    count = forms = 0
    for basis in cases:
        engine = ProjectionAnswers(basis, 8, 3)
        projector = LimbProjection(engine, 410)
        shifts = (-24, -7, -1, 0, 1, 7, 24)
        signs = tuple(product((-1, 0, 1), repeat=len(basis)))
        targets = [dot(s, engine.weights)+shift for s, shift in product(signs, shifts)]
        cases_for_projection = [-2**408, -2**403+3, -2, -1, 0, 1, 2, 2**410-1]
        for t, cert in zip(targets, projector.certificates(targets), strict=True):
            assert cert is not None
            assert dot(cert.coefficients, engine.weights)+8*cert.residual == t
            count += 1
        if basis:
            all_targets = targets + cases_for_projection
            projected = projector.rounded_mod(all_targets)
            for j, row in enumerate(projected):
                for target, residue in zip(all_targets, row, strict=True):
                    exact = F(engine.numerators[j]*target, engine.denominator)
                    shift = (exact-residue+projector.base//2)//projector.base
                    rounded = shift*projector.base+residue
                    assert abs(exact-rounded) <= F(5, 8)
        sample = targets[::max(1, len(targets)//4)][:4]
        certificates = projector.certificates(sample)
        new = [dot(c.coefficients, engine.new)+c.residual for c in certificates]
        forms += bounded_signs((*[F(t, 8) for t in sample], 1), (*new, 1), 3)
    large = LimbProjection(ProjectionAnswers((F(1),), 8, 3), 410)
    assert large.certificates([2**400, -2**400]) == [None, None]
    return count, forms


def check_cold():
    result = []
    for orientation in (-1, 1):
        calibration = ColdMotherChart(((1, orientation*pow2(-400)),))
        try:
            calibration.reply((0, 0))
        except Restart:
            assert calibration.counters["restarts"] == 1
        else:
            raise AssertionError("expected a cold restart")
        first, _, _, _, _ = calibration.reply((0, 0))
        assert first == [(F(1), F(0))]
        difference = calibration.decoded[(0,)]-calibration.decoded[(1,)]
        assert difference == 400
        before = calibration.counters.copy()
        assert calibration.cached_reply((difference+2, 0)) is None
        cached = calibration.cached_reply((difference, 0))
        assert calibration.counters == before
        second, dual, pivots, _, _ = calibration.reply((difference, 0))
        assert cached == (second, dual, pivots)
        assert second == [(F(1), F(orientation))]
        assert dual == [(F(-orientation), F(1))]
        assert exact_labels(second, pivots, calibration.eps) == (orientation, orientation)
        result.append(dict(calibration.counters))
    matrix = ((1, -1, -1, 1, 1, 0, 0), (0, 1, -1, 1, 0, 1, 0),
              (0, 0, 1, 1, 0, 0, 1))
    calibration = ColdMotherChart(matrix, (4, 5, 6))
    price = (-5, -5, -5, -5, 5, 5, 5)
    table, dual, pivots, initial, exchanges = calibration.reply(price)
    scaled = [[a*pow2(-p) for a,p in zip(row, price, strict=True)] for row in matrix]
    true = basis_tableau(scaled, pivots)
    assert initial == (0, 1, 2) and exchanges >= 1
    assert all(abs(a-b) <= calibration.error for row, ref in zip(table, true, strict=True)
               for a,b in zip(row, ref, strict=True))
    labels = exact_labels(table, pivots, calibration.eps)
    assert labels == exact_labels(true, pivots, calibration.eps)
    return {"dyadic_rays": result, "exchanging_chart": dict(calibration.counters),
            "exchanges": exchanges, "labels": labels}


def check_cache_family():
    n, rank = 8, 4
    primes = (11, 13, 17, 19, 23, 29, 31, 37)
    mother = [[p*i**row for i, p in enumerate(primes, 1)] for row in range(rank)]
    calibration = ColdMotherChart(mother)
    reached = set()
    for basis in combinations(range(n), rank):
        price = tuple(-100 if i in basis else 100 for i in range(n))
        _, _, terminal, _, _ = calibration.reply(price)
        key = tuple(sorted(terminal))
        assert key == basis and key in calibration.decoded
        reached.add(abs(calibration.raw[key]))
    assert len(reached) == comb(n, rank)
    assert calibration.counters["restarts"] == 0
    return {"distinct_mother_values": len(reached), **dict(calibration.counters)}


def check_dense_swaps():
    copies = 2
    rank, tail = 3*copies, 4*copies
    gadget = ((1, F(-3, 4), F(-3, 4), F(3, 4)), (0, 1, F(-3, 4), F(3, 4)),
              (0, 0, 1, F(3, 4)))
    rng = Random(25)
    result = []
    for i in range(rank):
        row = [F(rng.randint(1, 1009), 2**32) for _ in range(tail)]
        start = 4*(i//3)
        for j, value in enumerate(gadget[i % 3], start):
            row[j] += value
        row.extend(F(int(i == j)) for j in range(rank))
        result.append(row)
    calibration = ColdMotherChart(result, range(tail, tail+rank))
    price = (-5,)*tail + (5,)*rank
    _, _, terminal, initial, exchanges = calibration.reply(price)
    assert initial == (0, 1, 2, 4, 5, 6)
    assert calibration.scan_bases == [initial, (3, 1, 2, 4, 5, 6), terminal]
    assert terminal == (3, 1, 2, 7, 5, 6) and exchanges == copies
    keys = set()
    for basis in calibration.scan_bases:
        for j in range(rank):
            for incoming in range(rank+tail):
                if incoming not in basis:
                    key = tuple(sorted((*basis[:j], incoming, *basis[j+1:])))
                    assert calibration.minor(key) != 0 and key in calibration.decoded
                    keys.add(key)
    return {"exchanges": exchanges, "distinct_sweep_neighbors": len(keys)}


if __name__ == "__main__":
    certificates, signs = check_projection()
    print(json.dumps({
        "projection_certificates": certificates,
        "affine_signs": signs,
        "power_decodes": check_powers(),
        "cold": check_cold(),
        "cache_family": check_cache_family(),
        "dense_swaps": check_dense_swaps(),
    }, sort_keys=True))
