"""Exact checks for reflection feedback and certificate recovery along a price ray."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / "research" / "stage16")]

from research.stage15.block_intervals import dot, solve_square
from research.stage15.check_cactus import determinant, independent_rows
from research.stage16.check_basis import precision
from research.stage16.check_lp import kernel
from research.stage19.certificate_histories import make_chart
from research.stage25.calibration import Restart
from research.stage26.basis import check_chart, parameters, scaled_basis
from research.stage27.decoder import ModularMotherChart, pow2
from research.stage28.oracle import verify_original


def sign(value):
    return (value > 0) - (value < 0)


def trim(coefficients):
    coefficients = list(coefficients)
    while coefficients and not coefficients[-1]:
        coefficients.pop()
    return tuple(coefficients)


def add(left, right):
    coefficients = list(left) + [F(0)] * max(0, len(right) - len(left))
    for i, value in enumerate(right):
        coefficients[i] += value
    return trim(coefficients)


def scale(polynomial, factor):
    return trim(factor * value for value in polynomial)


def multiply(left, right):
    if not left or not right:
        return ()
    coefficients = [F(0)] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        if a:
            for j, b in enumerate(right):
                coefficients[i + j] += a * b
    return trim(coefficients)


def jet(polynomial):
    result = [polynomial]
    while len(result[-1]) > 1:
        result.append(tuple(i * coefficient for i, coefficient in enumerate(result[-1]) if i))
    return result


def at_value(polynomial, value):
    result = F(0)
    for coefficient in reversed(polynomial):
        result = value * result + coefficient
    return result


def remainder(dividend, divisor):
    dividend = list(dividend)
    for shift in range(len(dividend) - len(divisor), -1, -1):
        factor = dividend[shift + len(divisor) - 1] / divisor[-1]
        if factor:
            for j, coefficient in enumerate(divisor):
                dividend[shift + j] -= factor * coefficient
    return trim(dividend[:len(divisor) - 1])


def variations(signs):
    signs = [value for value in signs if value]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def tarski(root_polynomial, tested):
    """The Sturm–Tarski query counts distinct roots with their tested signs."""
    derivative = jet(root_polynomial)[1]
    a, b = root_polynomial, remainder(multiply(derivative, tested), root_polynomial)
    plus, minus = [], []
    while a:
        plus.append(sign(a[-1]))
        minus.append(plus[-1] * (-1) ** (len(a) - 1))
        a, b = b, scale(remainder(a, b), -1) if b else ()
        if b:
            b = scale(b, 1 / abs(b[-1]))
    return variations(minus) - variations(plus)


def signs_on_roots(root_polynomial, tests):
    """Reference tensor update. Retain only conditions that occur at a root."""
    unique = {}
    factors = []
    for polynomial in tests:
        if len(polynomial) <= 1:
            factors.append((None, sign(polynomial[0]) if polynomial else 0))
            continue
        monic = scale(polynomial, 1 / polynomial[-1])
        if monic not in unique:
            unique[monic] = len(unique)
        factors.append((unique[monic], sign(polynomial[-1])))

    if not tarski(root_polynomial, (F(1),)):
        return []
    conditions = [()]
    queries = [((), (F(1),))]
    for polynomial in unique:
        reduced = remainder(polynomial, root_polynomial)
        powers = [(F(1),), reduced, remainder(multiply(reduced, reduced), root_polynomial)]
        candidates = [old + (next_sign,) for old, next_sign in product(conditions, (-1, 0, 1))]
        descriptions = [
            (old + (exponent,), remainder(multiply(value, powers[exponent]), root_polynomial))
            for (old, value), exponent in product(queries, range(3))
        ]
        matrix = [[sign_product(condition, exponents) for condition in candidates]
                  for exponents, _ in descriptions]
        counts = solve_square(matrix, [tarski(root_polynomial, value) for _, value in descriptions])
        assert counts is not None and all(c >= 0 and c.denominator == 1 for c in counts)
        kept = [i for i, c in enumerate(counts) if c]
        conditions = [candidates[i] for i in kept]
        independent = independent_rows([[row[i] for i in kept] for row in matrix])
        queries = [descriptions[j] for j in independent]
        assert len(queries) == len(conditions)
    return [tuple(factor if j is None else factor * condition[j] for j, factor in factors)
            for condition in conditions]


def sign_product(condition, exponents):
    value = 1
    for atom, exponent in zip(condition, exponents, strict=True):
        value *= atom ** exponent
    return value


@dataclass(frozen=True)
class Sample:
    value: F | None = None
    seed: tuple | None = None
    thom: tuple = ()
    right: bool = False

    @property
    def kind(self):
        if self.value is not None:
            return "rational"
        if self.seed is None:
            return "right_of_zero"
        return "right_of_root" if self.right else "root"


def first_sign(values):
    return next((value for value in values if value), 0)


def find_sample(polynomials, target, candidates=()):
    """Cover the positive line by zero's right side, and all roots and right sides."""
    def works(condition):
        return condition[target] > 0 and min(condition) >= 0

    for value in candidates:
        if value > 0 and works(tuple(sign(at_value(poly, value)) for poly in polynomials)):
            return Sample(value=value)
    if works(tuple(first_sign(map(sign, poly)) for poly in polynomials)):
        return Sample()

    seeds = dict.fromkeys(scale(poly, 1 / poly[-1]) for poly in polynomials if len(poly) > 1)
    jets = [jet(poly) for poly in polynomials]
    for seed in seeds:
        thom_tests = jet(seed)[1:]
        tests = [(F(0), F(1)), *thom_tests, *(row for chain in jets for row in chain)]
        for condition in signs_on_roots(seed, tests):
            if condition[0] <= 0:
                continue
            at_root, on_right = [], []
            rest = 1 + len(thom_tests)
            for chain in jets:
                at_root.append(condition[rest])
                on_right.append(first_sign(condition[rest:rest + len(chain)]))
                rest += len(chain)
            for right, labels in ((True, on_right), (False, at_root)):
                if works(labels):
                    return Sample(seed=seed, thom=condition[1:1 + len(thom_tests)], right=right)
    return None


def sample_signs(sample, polynomials):
    if sample.value is not None:
        return tuple(sign(at_value(poly, sample.value)) for poly in polynomials)
    if sample.seed is None:
        return tuple(first_sign(map(sign, poly)) for poly in polynomials)
    thom_tests = jet(sample.seed)[1:]
    jets = [jet(poly) if sample.right else [poly] for poly in polynomials]
    tests = [*thom_tests, *(entry for chain in jets for entry in chain)]
    matching = [row for row in signs_on_roots(sample.seed, tests)
                if row[:len(thom_tests)] == sample.thom]
    assert len(matching) == 1
    condition = matching[0]
    signs = []
    offset = len(thom_tests)
    for chain in jets:
        signs.append(first_sign(condition[offset:offset + len(chain)]))
        offset += len(chain)
    return tuple(signs)


def projection_data(rows, scales):
    scaled = [tuple(a * d for a, d in zip(row, scales, strict=True)) for row in rows]
    gram = [[dot(left, right) for right in scaled] for left in scaled]
    denominator = determinant(gram)
    assert denominator > 0
    coefficients = solve_square(gram, [sum(row) for row in scaled])
    projection = tuple(dot(column, coefficients) for column in zip(*scaled, strict=True))
    return denominator, projection


def interpolation_basis(degree):
    points = range(1, degree + 2)
    basis = []
    for point in points:
        polynomial = (F(1),)
        denominator = 1
        for other in points:
            if other != point:
                polynomial = multiply(polynomial, (F(-other), F(1)))
                denominator *= point - other
        basis.append(scale(polynomial, F(1, denominator)))
    return basis


def interpolate(basis, values):
    polynomial = ()
    for element, value in zip(basis, values, strict=True):
        polynomial = add(polynomial, scale(element, value))
    return polynomial


def projection_polynomials(rows, scales, direction):
    degree = 2 * len(rows) * max(direction, default=0)
    basis = interpolation_basis(degree)
    values = []
    for t in range(1, degree + 2):
        d = [s * t ** k for s, k in zip(scales, direction, strict=True)]
        denominator, projection = projection_data(rows, d)
        values.append((denominator, *(denominator * value for value in projection)))
    denominator, *positive = [interpolate(basis, col) for col in zip(*values, strict=True)]
    negative = [add(denominator, scale(poly, -1)) for poly in positive]
    # Undo the reciprocal scaling; a common positive power clears negative exponents.
    biggest = max(direction, default=0)
    unscaled_positive = [((F(0),) * (biggest - k) + scale(poly, 1 / d)) if poly else ()
                         for poly, d, k in zip(positive, scales, direction, strict=True)]
    unscaled_negative = [((F(0),) * k + scale(poly, d)) if poly else ()
                         for poly, d, k in zip(negative, scales, direction, strict=True)]
    return {1: unscaled_positive, -1: unscaled_negative}


def to_original_circuit(rows, orthogonal, polynomials, sample, target):
    """Use signs at the symbolic sample to reduce support, never evaluate its root."""
    n = len(polynomials)
    drops = 0
    while True:
        signs = sample_signs(sample, polynomials)
        assert signs[target] == 1 and min(signs) >= 0
        support = tuple(i for i, value in enumerate(signs) if value)
        equations = [[row[i] for row in rows] for i in range(n) if not signs[i] or i == target]
        directions = kernel(equations, len(rows))
        if not directions:
            break
        direction = [dot(column, directions[0]) for column in zip(*rows, strict=True)]
        if max(direction) <= 0:
            direction = [-value for value in direction]
        indices = [i for i in support if direction[i] > 0]
        pivot = indices[0]
        for i in indices[1:]:
            difference = add(scale(polynomials[i], direction[pivot]),
                             scale(polynomials[pivot], -direction[i]))
            if sample_signs(sample, (difference,))[0] < 0:
                pivot = i
        polynomials = [add(scale(poly, direction[pivot]),
                           scale(polynomials[pivot], -d))
                       for poly, d in zip(polynomials, direction, strict=True)]
        drops += 1
        assert drops < n
    line = kernel([[row[i] for i in support] for row in orthogonal], len(support))
    assert len(line) == 1
    size = line[0][support.index(target)]
    witness = [F(0)] * n
    for j, value in zip(support, line[0], strict=True):
        witness[j] = value / size
    assert min(witness) >= 0 and witness[target] == 1
    assert all(dot(row, witness) == 0 for row in orthogonal)
    return witness, drops


def quote(chart, price, counts):
    while True:
        try:
            result = chart.reply(price)
        except Restart:
            counts["restarts"] += 1
            continue
        counts["successful_quotes"] += 1
        check_chart(chart, result, chart.scales)
        return result


def reflection(short):
    _, projected = projection_data(short, (F(1),) * len(short[0]))
    result = tuple(2*x - 1 for x in projected)
    assert dot(result, result) == len(result)
    return result


def cheaper_next_price(price, short):
    direction = [F((16 * x + F(1, 2)) // 1, 16) for x in reflection(short)]
    step = F(1, 8 * len(price))
    return tuple(a + step * b for a, b in zip(price, direction, strict=True))


def block_price(chart, reply, old_price):
    pivots = set(reply[2])
    rows, triangle = chart.stored_triangle
    scores = [chart.scores(row, old_price) for row in rows]
    gaps = [score[s] - score[t] for t, score in zip(triangle, scores, strict=True)
            if t in pivots for s in score if s not in pivots]
    if not gaps:
        return None
    gap = max(gaps) // 1
    return tuple(p if j in pivots else p + gap for j, p in enumerate(old_price))


def cutoff(n):
    _, error, _ = precision(n)
    return parameters(n, error.denominator.bit_length() - 1).cutoff


def dense_family():
    diagonal = (15, 12, 10, 12, 16, 14, 14, 16)
    successor = (16, 3, 8, 9, 9, 5, 4, 4)
    r = len(diagonal)
    return [[F(diagonal[j], 16) if i == j else F(-successor[j], 16) if i == (j + 1) % r
             else F(-1, 256) for j in range(r)] for i in range(r)]


def dense_traces():
    g = dense_family()
    r, n = len(g), 2 * len(g)
    height = cutoff(n) + 64
    raw, orthogonal = make_chart([[pow2(-height)*value for value in row] for row in g])
    results = []
    for side in (1, -1):
        rows, dual = (raw, orthogonal) if side == 1 else (orthogonal, raw)
        basis = tuple(range(r)) if side == 1 else tuple(range(r, n))
        chart = ModularMotherChart(rows, basis)
        counts = Counter()
        first = (0,) * n
        cold = quote(chart, first, counts)
        scales = tuple(chart.scales)
        assert scales == (F(1),) * n and cold[2] == basis
        assert cold[0] == [tuple(F(i == j) for j in range(n)) for i in basis]
        assert (1 if r in cold[2] else -1) == -side
        direction = tuple(int(i not in cold[2]) for i in range(n))
        second = block_price(chart, cold, first)
        assert second == tuple(-height*k for k in direction)
        ray_factor = pow2(-min(second))
        ray_scales = tuple(d * ray_factor ** k for d, k in zip(scales, direction, strict=True))

        # The original ray can certify without asking the planned second price.
        polynomials = projection_polynomials(rows, ray_scales, direction)
        assert at_value(polynomials[side][r], 1 / ray_factor) < 0
        sample = find_sample(polynomials[side], r, candidates=(F(1),))
        assert sample is not None and sample.kind == "rational"
        witness, drops = to_original_circuit(
            rows if side == 1 else dual, dual if side == 1 else rows,
            polynomials[side], sample, r,
        )
        assert all(witness[i] > 0 for i in range(r))
        result = verify_original(rows, dual, witness, side, r)

        # Independently send the planned next price to the actual calibration.
        warm = quote(chart, second, counts)
        original_chart = scaled_basis(rows, chart.scales, warm[2])
        _, next_projection = projection_data(original_chart, (F(1),) * n)
        assert min(next_projection if side == 1 else [1-x for x in next_projection]) > 0
        counts["cold_wrong_target"] += 1
        results.append({"outcome": result, "prices": [first, second],
                        "final_pivots": warm[2], "ray_sample": sample.kind,
                        "support_drops": drops, "forced_original_rows": r, **counts})
    return results


def symbolic_traces():
    results = []
    for g, direction, target in (
        ([[F(1, 4), F(-1, 4)], [F(-1, 2), F(1)]], (0, 0, 1, 1), 2),
        ([[F(0), F(0)], [F(1), F(-3)]], (0, 0, 0, 2), 0),
    ):
        rows, dual = make_chart(g)
        scales = (F(1),) * len(direction)
        polynomials = projection_polynomials(rows, scales, direction)
        sample = find_sample(polynomials[1], target, candidates=(F(1),))
        assert sample is not None and sample.value is None and sample.seed is not None
        witness, drops = to_original_circuit(rows, dual, polynomials[1], sample, target)
        result = verify_original(rows, dual, witness, 1, target)
        results.append({"sample": sample.kind, "seed_degree": len(sample.seed) - 1,
                        "support_drops": drops, "outcome": result})
    assert {row["sample"] for row in results} == {"root", "right_of_root"}
    assert results[0]["support_drops"] > 0
    return results


def repeated_root_checks():
    rng = Random(29)
    root_counts = 0
    for _ in range(24):
        roots = sorted({F(rng.randrange(-6, 7), rng.randrange(1, 4)) for _ in range(4)})
        polynomial = (F(1),)
        for root in roots:
            for _ in range(rng.randrange(1, 4)):
                polynomial = multiply(polynomial, (-root, F(1)))
        tests = [(F(0), F(1)), ()]
        tests.extend(trim(F(rng.randrange(-3, 4)) for _ in range(4)) for _ in range(4))
        tests.extend((-root, F(1)) for root in roots)
        wanted = {tuple(sign(at_value(test, root)) for test in tests) for root in roots}
        assert set(signs_on_roots(polynomial, tests)) == wanted
        for test in tests:
            assert tarski(polynomial, test) == sum(sign(at_value(test, r)) for r in roots)
        root_counts += len(roots)
    return {"polynomials": 24, "distinct_roots": root_counts}


def missing_ray():
    g = [[F(a) for a in row] for row in ((1, -1, 4, 9, 6), (-2, 5, 3, 4, 1))]
    n, target = len(g) + len(g[0]), 2
    height = cutoff(n) + 64
    raw, dual = make_chart([[pow2(-height)*value for value in row] for row in g])
    chart = ModularMotherChart(raw, (0, 1))
    counts = Counter()
    short = quote(chart, (0,) * n, counts)
    assert tuple(chart.scales) == (F(1),) * n and short[2] == (0, 1)
    assert short[0] == [tuple(F(i == j) for j in range(n)) for i in short[2]]
    direction = tuple(int(i not in short[2]) for i in range(n))
    rows, _ = make_chart(g)
    polynomials = projection_polynomials(rows, (F(1),) * n, direction)
    target_polynomial = polynomials[1][target]
    assert tuple(a for a in target_polynomial if a) == (-1, -3, -168, -656)
    assert find_sample(polynomials[1], target) is None
    coefficients = (F(5, 2), F(1))
    witness = tuple(dot(col, coefficients) for col in zip(*raw, strict=True))
    assert min(witness) > 0
    normalized = tuple(x / witness[target] for x in witness)
    result = verify_original(raw, dual, normalized, 1, target)
    return {"outcome": result, "target_coefficients": list(map(int, target_polynomial)),
            "target": target, "universal_over_positive_scales_on_ray": True, **counts}


def gradual_paths():
    results = []
    n = 2
    height = cutoff(n) + 32
    tau = pow2(-height)
    for side in (1, -1):
        rows, dual = make_chart([[side*tau]])
        chart = ModularMotherChart(rows, (0,))
        counts = Counter()
        price = (F(0), F(0))
        visited = []
        target = 1 if side == 1 else 0
        witness = rows[0] if side == 1 else dual[0]
        outcome = verify_original(rows, dual, tuple(v/witness[target] for v in witness), side, target)
        for _ in range(4):
            reply = quote(chart, price, counts)
            short_direction = reflection(reply[0])
            assert short_direction == (1, -1)
            _, original_projection = projection_data(rows, chart.scales)
            original_reflection = [2*x - 1 for x in original_projection]
            true_scaled = [value*(scale if side == 1 else 1/scale)
                           for value, scale in zip(witness, chart.scales, strict=True)]
            assert side * dot(true_scaled, original_reflection) == sum(true_scaled)
            assert side * dot(true_scaled, short_direction) >= F(15, 16) * sum(true_scaled)
            visited.append(tuple(map(str, price)))
            price = cheaper_next_price(price, reply[0])
            assert side * price[target] < 0
        results.append({"outcome": outcome, "quotes": visited, "target": target,
                        "next_price": tuple(map(str, price)), **counts})
    return results


if __name__ == "__main__":
    print(json.dumps({"projection_steps": gradual_paths(), "dense": dense_traces(),
                      "symbolic": symbolic_traces(), "missing_ray": missing_ray(),
                      "repeated_roots": repeated_root_checks()},
                     sort_keys=True))
