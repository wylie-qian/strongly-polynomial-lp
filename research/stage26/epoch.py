"""Exact checks for circuit-specific extension and calibration replay."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, prod
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage17.real_trace import basis_tableau, dot, dyadic_log, pow2, signed
from research.stage21.check_calibration_digits import direct_integer
from research.stage25.calibration import ColdMotherChart, Restart, exact_labels, scaled_log
from research.stage25.charge import TREES


def forms(dimension, budget):
    if dimension == 0:
        yield ()
        return
    for coefficient in range(-budget, budget + 1):
        for tail in forms(dimension - 1, budget - abs(coefficient)):
            yield (coefficient, *tail)


def extend_one(old, new, unknown, bound):
    lower = []
    upper = []
    signs = Counter()
    for *coefficients, slope in forms(len(old) + 2, bound):
        constant = dot(coefficients, (1, *new))
        sign = signed(dot(coefficients, (1, *old)) + slope * unknown)
        signs[sign] += 1
        if not slope:
            assert signed(constant) == sign
            continue
        root = F(-constant, slope)
        if sign * slope >= 0:
            lower.append((root, sign != 0))
        if sign * slope <= 0:
            upper.append((root, sign != 0))
    low = max(lower)
    high = min(upper, key=lambda edge: (edge[0], not edge[1]))
    assert low[0] < high[0] or (low[0] == high[0] and not low[1] and not high[1])
    extension = (low[0] + high[0]) / 2
    for row in forms(len(old) + 2, bound):
        assert signed(dot(row, (1, *old, unknown))) == signed(dot(row, (1, *new, extension)))
    return extension, signs


def check_extension():
    cases = (
        ((F(40),), (F(37),), F(20), F(37, 2)),
        ((F(40),), (F(37),), F(19), None),
        ((F(1, 2), F(120)), (F(1, 2), F(118)), F(-60), F(-59)),
        ((F(70), F(70)), (F(100), F(100)), F(35), F(50)),
    )
    count = 0
    checks = Counter()
    for old, new, unknown, exact in cases:
        assert old != new
        for row in forms(len(old) + 1, 2 * 3**2):
            assert signed(dot(row, (1, *old))) == signed(dot(row, (1, *new)))
            count += 1
        extension, signs = extend_one(old, new, unknown, 3)
        assert extension != unknown
        if exact is not None:
            assert extension == exact
        checks.update(signs)
    return {"parameter_forms": count, "extended_forms": dict(checks)}


def add_row_constraints(edges, side, proxy, true, price, cutoff):
    grid = pow2(-cutoff)
    score = {i: proxy[i] - side * price[i] for i in proxy}
    top = max(score, key=score.get)
    for i, value in score.items():
        a, b = (i, top) if side == 1 else (top, i)
        delta = true[i] - true[top]
        w = value - score[top]
        upper = grid * ceil(w / grid) if w >= -cutoff else -cutoff
        edges.append((a, b, upper - delta))
        if w >= -cutoff:
            lower = grid * (w // grid)
            edges.append((b, a, delta - lower))


def lift(edges, coordinates):
    potentials = [F(0)] * coordinates
    for _ in range(coordinates):
        changed = False
        for i, j, upper in edges:
            if potentials[j] > potentials[i] + upper:
                potentials[j] = potentials[i] + upper
                changed = True
        if not changed:
            break
    assert all(potentials[j] <= potentials[i] + upper for i, j, upper in edges)
    assert all(p.denominator == 1 for p in potentials)
    return tuple(int(p) for p in potentials)


def check_sparse_lift():
    positive = ((1, 0, -1, 1), (0, 1, 1, 1))
    negative = ((1, -1, 1, 0), (-1, -1, 0, 1))
    witness = (1, 1, 0, 2)
    assert tuple(map(sum, zip(*positive))) == witness
    assert all(dot(witness, row) == 0 for row in negative)
    assert any(row[2] != 0 for row in positive)
    assert all(a * 1 <= b for a, b in zip((-1, -1, -1), (0, -1, 1), strict=True))
    assert dot((1, 0, 2), (2, -1, -1)) == 0 and dot((1, 0, 2), (-1, 1, 0)) < 0
    examples = (
        (1, positive, (0, 1), ((0, 0, 0, 0), (-1, 0, 0, 0), (-2, 0, 0, 0),
                               (0, -2, 3, 0), (-1, 0, 4, 0))),
        (-1, negative, (2, 3), ((1, 1, 0, 0), (2, 1, 0, 0), (0, 0, -1, -1),
                               (1, 1, -2, 0), (0, 1, -2, -1))),
    )
    count = Counter()
    for side, rows, source, prices in examples:
        chart = ColdMotherChart(rows, source)
        support = tuple(i for i, v in enumerate(witness) if v)
        keys = {i: tuple(sorted((2, i))) for i in support}
        if side == -1:
            keys = {i: tuple(j for j in range(4) if j not in key) for i, key in keys.items()}
        witness_logs = {i: dyadic_log(abs(chart.minor(key))) for i, key in keys.items()}
        assert witness_logs == {i: dyadic_log(witness[i]) for i in support}
        for price in prices:
            table, dual, pivots, initial, _ = chart.reply(price)
            missing = set(keys.values()) - chart.decoded.keys()
            assert len(missing) == 1
            count["unseen_witness_minors"] += len(missing)
            observed = [chart.cofactor_row(initial[:j-1], j) for j in range(1, chart.rank+1)]
            for basis in chart.scan_bases:
                observed.extend(chart.cofactor_row(basis[:i] + basis[i+1:], chart.rank)
                                for i in range(chart.rank))
            edges = []
            for row in observed:
                proxy = {i: chart.decoded[key] for i, (key, _) in row.items()}
                true = {i: dyadic_log(abs(chart.minor(key))) for i, (key, _) in row.items()}
                assert proxy == true
                add_row_constraints(edges, 1, proxy, true, price, chart.cutoff)
            add_row_constraints(edges, side, witness_logs, witness_logs, price, chart.cutoff)
            effective = lift(edges, chart.n)
            scaled = [[a * pow2(-p) for a, p in zip(row, effective, strict=True)] for row in rows]
            actual = basis_tableau(scaled, pivots)
            assert all(abs(a-b) <= chart.error
                       for r, s in zip(actual, table, strict=True) for a, b in zip(r, s, strict=True))
            actual_dual = chart.dual_chart(actual, pivots)
            assert all(abs(a-b) <= chart.error
                       for r, s in zip(actual_dual, dual, strict=True)
                       for a, b in zip(r, s, strict=True))
            scores = {i: 1 + witness_logs[i] - side * price[i] for i in support}
            winners = [i for i in support if scores[i] == max(scores.values())]
            visibility = {i: witness[i] * pow2(-side * effective[i]) for i in support}
            labels = exact_labels(table, pivots, chart.eps)
            assert all(labels[i] == side and 3 * visibility[i] >= max(visibility.values()) for i in winners)
            count["tied_winner_quotes"] += len(winners) > 1
            count["winner_labels"] += len(winners)
            count["quote_lifts"] += 1
            count["lift_constraints"] += len(edges)
        assert chart.counters["restarts"] == 0
    return dict(count)


def logarithm_bound(magnitude, limit):
    value = max(magnitude, 1 / F(magnitude))
    exponent, power = 1, 2
    while value >= power:
        if exponent == limit:
            return None
        exponent *= 2
        power *= power
    return exponent


class OutOfRange(Exception):
    pass


class GridChart(ColdMotherChart):
    """Small test driver for the direct grid path, before any large minor is read."""

    def __init__(self, rows, basis, limit):
        super().__init__(rows, basis)
        self.limit = limit

    def batch(self, rows):
        keys = {key for row in rows for key, _ in row.values()} | {self.reference_key}
        for key in sorted(keys - self.decoded.keys()):
            magnitude = abs(self.raw[key])
            if logarithm_bound(magnitude, self.limit) is None:
                raise OutOfRange(key)
            self.decoded[key] = F(scaled_log(magnitude, self.q), self.q)


def check_grid_and_replay():
    small = F(1, 2**400)
    rows = ((1, 0, -1, -1), (0, 1, 1, 1 + small))
    chart = ColdMotherChart(rows, (0, 1))
    grid = GridChart(rows, (0, 1), 256)
    history = []
    for price in ((0, 0, 0, 0), (-1, 0, 1, 0), (0, -2, 3, 0)):
        old, dual, pivots, _, _ = chart.reply(price)
        assert grid.reply(price)[:3] == (old, dual, pivots)
        labels = exact_labels(old, pivots, chart.eps)
        history.append((price, chart.last_stencil, old, dual, labels))
    missing = (2, 3)
    assert missing not in chart.decoded and missing not in grid.decoded
    assert abs(chart.minor(missing)) == small
    assert tuple(map(sum, zip(*rows))) == (1, 1, 0, small)
    assert dyadic_log(small) == -400
    late_price = (0, 0, -1, 0)
    try:
        grid.reply(late_price)
    except OutOfRange as error:
        assert error.args == (missing,)
    else:
        raise AssertionError("expected the large minor guard to activate")
    try:
        chart.reply(late_price)
    except Restart:
        assert chart.learned == [missing]
    else:
        raise AssertionError("expected a restart driven by the missing minor")
    for price, (stencil, pivots), old, dual, labels in history:
        chart.batch(stencil)
        exchange, table = chart.inspect_stencil(stencil, pivots, price)
        assert exchange is None and table == old
        assert chart.dual_chart(table, pivots) == dual
        assert exact_labels(table, pivots, chart.eps) == labels
    new, _, pivots, _, _ = chart.reply(late_price)
    assert exact_labels(new, pivots, chart.eps)[0] == 1
    assert chart.counters["restarts"] == 1

    pairs = [max(abs(a), abs(b)) for row in rows for value in row
             for a, b in (F(value).as_integer_ratio(),)]
    assert logarithm_bound(max(pairs), 256) is None
    h = logarithm_bound(max(pairs), 512)
    assert h == 512
    limit = 4 * (h + 2)
    minors = 0
    for key in combinations(range(chart.n), chart.rank):
        magnitude = abs(chart.minor(key))
        if magnitude:
            assert pow2(-limit) < magnitude < pow2(limit)
            numerator = scaled_log(magnitude, 16)
            assert pow2(numerator - 1) <= magnitude**16 <= pow2(numerator + 1)
            minors += 1
    return {
        "large_minor_restarts": chart.counters["restarts"], "replayed_quotes": len(history),
        "lazy_grid_quotes": len(history), "grid_and_height_checked_minors": minors,
    }


def check_budgets():
    slots = (7, 6, 5, 4)
    quotas = (F("27.794660018"), F(1), F(1), F(1))
    allowance = F("0.00004")
    credit = sum(q / TREES[k].exponent for k, q in zip(slots, quotas, strict=True))
    assert credit > 1
    prefix, bound, blocks = 3, 0, 0
    for k, q in zip(slots, quotas, strict=True):
        count = ceil((k + 1) * q / allowance)
        assert (k + 1) * q / count <= allowance
        blocks += count
        prefix += q
        bound = max(bound, 1 + prefix + k + 1 + 3 + (k + 1) * q / count)
    bound = max(bound, 1 + prefix + 7)
    assert bound <= F("42.794701")
    replay = 2 + F("34.743080661") + F("8.25001")
    assert replay == F("44.993090661")
    return {"grid_total_bound": str(bound), "grid_leaf_credit": str(credit), "grid_blocks": blocks,
            "replay_verification_bound": str(replay)}


def digit_candidates(rows, pivots, digits, modulus):
    free = [i for i in range(len(rows)) if i not in pivots]
    small_residue = {c % modulus: c for c in (-1, 0, 1)}
    for free_values in product((-1, 0, 1), repeat=len(free)):
        coefficients = [0] * len(rows)
        for i, coefficient in zip(free, free_values, strict=True):
            coefficients[i] = coefficient
        for j in reversed(range(len(pivots))):
            i = pivots[j]
            rhs = digits[j] - int(dot(coefficients, tuple(row[j] for row in rows)))
            residue = (rhs * pow(rows[i][j], -1, modulus)) % modulus
            if residue not in small_residue:
                break
            coefficients[i] = small_residue[residue]
        else:
            yield tuple(coefficients)


def check_digit_fibres():
    cases = (
        (((-2, 0, 0), (-1, -3, 0), (1, -1, -2)), (0, 1, 2), (65536, 1024, 24), (0, 0, 0)),
        (((-2,), (-1,)), (0,), (256,), (0, -5)),
    )
    count = Counter()
    for digits, pivots, scales, tail in cases:
        learned = tuple(int(dot(row, scales)) + e for row, e in zip(digits, tail, strict=True))
        request_logs = {int(dot(c, learned)) + error
                        for c in product((-1, 0, 1), repeat=len(learned)) for error in range(-3, 4)}
        request_logs.update(i * 5 * scales[0] for i in (-1, 1))
        # The entries of this rank-one LP mother are its actual maximum minors.
        learned_minors = tuple(pow2(value) for value in learned)
        mother = (*learned_minors, *(pow2(value) for value in sorted(request_logs)))
        assert tuple(dyadic_log(abs(value)) for value in mother[:len(learned)]) == learned
        true_weights = {dot(c, learned) for c in product((-1, 0, 1), repeat=len(learned))}
        for target in mother[len(learned):]:
            value = dyadic_log(abs(target))
            source = direct_integer(value, list(scales), 16, 10, 1, 16)
            accepted = None
            if source.kind == "success":
                for candidate in digit_candidates(digits, pivots, source.digits, 5):
                    product_value = prod(weight**coefficient
                                         for weight, coefficient in zip(learned_minors, candidate, strict=True))
                    ratio = target / product_value
                    if not F(1, 4) <= ratio <= 4:
                        count["modular_candidates_rejected_by_true_residual"] += 1
                        continue
                    assert source.digits == tuple(dot(candidate, column) for column in zip(*digits))
                    remainder = source.grid_numerator - dot(candidate, tail)
                    assert remainder == dyadic_log(ratio) and abs(remainder) <= 2
                    accepted = candidate
                    break
            assert (accepted is not None) == any(abs(value - exact) <= 2 for exact in true_weights)
            count["accepted" if accepted is not None else "rejected"] += 1
        if len(pivots) < len(learned):
            assert digits[0][0] == -2 and digits[1][0] == -1
            target = pow2(learned[1])
            assert target / (learned_minors[0] / learned_minors[1]) < F(1, 4)
    assert count["modular_candidates_rejected_by_true_residual"] > 0
    return dict(count)


if __name__ == "__main__":
    print(json.dumps({"extension": check_extension(), "sparse_lifts": check_sparse_lift(),
                      "replay": check_grid_and_replay(), "digit_fibres": check_digit_fibres(),
                      "budgets": check_budgets()}, indent=2))
