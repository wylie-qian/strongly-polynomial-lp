"""Exact checks for calibration via the original scalar matrix."""

from dataclasses import dataclass
from fractions import Fraction as F
from math import factorial
from pathlib import Path
from random import Random
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage24 import pooled
from research.stage24.calibration import ProjectionAnswers
from research.stage25.calibration import (
    ColdMotherChart, LimbProjection, Restart, basis_tableau, determinant,
    dyadic_log, exact_labels, pow2, short_pow2,
)
from research.stage25.rates import SLOTS, certified_schedule


@dataclass(frozen=True)
class LiftParameters:
    grid_bits: int
    cutoff: int
    log_type: int
    gap_budget: int


def parameters(n, precision_bits):
    gap_budget = n*n
    height = 1 << (gap_budget+2)
    inverse_bound = n * (n*height)**n
    grid_bits = precision_bits + (4096*n - 1).bit_length()
    cutoff = precision_bits + gap_budget + (4096*n*n*inverse_bound - 1).bit_length()
    log_type = (2*n*(cutoff+5)*(1 << grid_bits)-1).bit_length()
    return LiftParameters(grid_bits, cutoff, log_type, gap_budget)


def multiplicative_bounds(log_difference, spec):
    if log_difference < -spec.cutoff:
        return None, pow2(1-spec.cutoff)
    integer = log_difference // 1
    grid = pow2(-spec.grid_bits)
    fraction = grid * ((log_difference-integer)//grid)
    mantissa = short_pow2(fraction, spec.grid_bits)
    lower = pow2(integer) * (mantissa-16*grid)
    upper = pow2(integer) * (mantissa+16*grid)
    assert 0 < lower <= upper < 2
    return lower, upper


def path_scales(n, edges):
    """Shortest paths on positive weights, with a unit source edge at every slot."""
    scales = [F(1)] * n
    for _ in range(n-1):
        previous = scales
        scales = previous.copy()
        for start, end, weight in edges:
            scales[end] = min(scales[end], previous[start]*weight)
    assert all(scales[end] <= scales[start]*w for start, end, w in edges)
    return scales


def scaled_rows(quotients, maxima, pivots, differences, spec):
    n = len(quotients[0])
    groups = list(range(n))
    edges = []
    for row, pivot, diffs in zip(quotients, maxima, differences, strict=True):
        for slot, difference in diffs.items():
            if slot == pivot:
                continue
            magnitude = abs(row[slot])
            lower, upper = multiplicative_bounds(difference, spec)
            edges.append((pivot, slot, upper/magnitude))
            if lower is not None:
                edges.append((slot, pivot, magnitude/lower))
                old_group, new_group = groups[slot], groups[pivot]
                groups = [new_group if group == old_group else group for group in groups]
    scales = path_scales(n, edges)
    assert all(groups[t] == groups[p] for t, p in zip(maxima, pivots, strict=True))
    table = [[a*scales[s]/(row[t]*scales[t]) if groups[s] == groups[t] else F(0)
              for s, a in enumerate(row)] for row, t in zip(quotients, pivots, strict=True)]
    assert all(abs(a) < 1 << (spec.gap_budget+2) for row in table for a in row)
    return table, scales, groups


def matrix_product(left, right):
    columns = tuple(zip(*right))
    return [[sum(a*b for a, b in zip(row, column, strict=True))
             for column in columns] for row in left]


def newton_chart(table, pivots):
    """Compute the whole adjugate and table at once via Newton's identities."""
    rank = len(pivots)
    base = [[row[i] for i in pivots] for row in table]
    powers = [[[int(i == j) for j in range(rank)] for i in range(rank)]]
    for _ in range(rank):
        powers.append(matrix_product(powers[-1], base))
    traces = [sum(power[i][i] for i in range(rank)) for power in powers]
    coefficients = [1]
    for k in range(1, rank+1):
        coefficients.append(sum((-1)**(j-1)*(factorial(k-1)//factorial(k-j))
                                * coefficients[k-j]*traces[j] for j in range(1, k+1)))
    assert coefficients[-1] != 0
    weights = [(-1)**(rank-1+j)*(factorial(rank-1)//factorial(j))*coefficients[j]
               for j in range(rank)]
    adjugate = [[sum(weights[j]*powers[rank-1-j][s][t] for j in range(rank))
                 for t in range(rank)] for s in range(rank)]
    return [[F(rank*a, coefficients[-1]) for a in row] for row in matrix_product(adjugate, table)]


def bounded_chart(table, pivots):
    pivots = list(pivots)
    exchanges = 0
    while True:
        chart = newton_chart(table, pivots)
        choice = next(((i, max(range(len(row)), key=lambda s: abs(row[s])))
                       for i, row in enumerate(chart) if max(map(abs, row)) > 2), None)
        if choice is None:
            return chart, tuple(pivots), exchanges
        i, slot = choice
        pivots[i] = slot
        exchanges += 1


class ShadowChart(ColdMotherChart):
    """Uses the Stage 25 decoder on the triangular rows, with no more requests."""

    def __init__(self, rows, original_basis=None):
        super().__init__(rows, original_basis)
        self.spec = parameters(self.n, -dyadic_log(self.error))
        d = 2*self.n
        size = ((d+1)**(7*d*d+8)-1).bit_length()+1
        self.q = 1 << ((4*size*(1 << self.spec.log_type)-1).bit_length())
        budget = (1 << self.spec.log_type)*(size+4)*self.q
        self.type_budget = (size+1)*budget**(size+1)
        self.engine = ProjectionAnswers((), self.q, self.type_budget)
        self.target_bits = self.q.bit_length()+1024
        self.projector = LimbProjection(self.engine, self.target_bits)
        self.stored_triangle = None

    def fits(self, rows, pivots, price):
        for row, t in zip(rows, pivots, strict=True):
            score = self.scores(row, price)
            if max(score.values())-score[t] > self.spec.gap_budget:
                return False
        return True

    def triangle(self, price, trial_basis):
        if self.stored_triangle is not None:
            rows, pivots = self.stored_triangle
            if self.fits(rows, pivots, price):
                self.counters["warm_triangles"] += 1
                return rows, pivots
        if trial_basis is not None:
            pivots = tuple(trial_basis)
            rows = [self.cofactor_row(pivots[:i]+pivots[i+1:], self.rank)
                    for i in range(self.rank)]
            try:
                self.batch(rows)
            except Restart:
                self.stored_triangle = None
                raise
            self.counters["fixed_trials"] += 1
            if self.fits(rows, pivots, price):
                self.counters["fixed_hits"] += 1
                self.stored_triangle = (rows, pivots)
                return self.stored_triangle
        rows, pivots = [], []
        self.counters["cold_triangles"] += 1
        for rank in range(1, self.rank+1):
            row = self.cofactor_row(pivots, rank)
            try:
                self.batch((row,))
            except Restart:
                self.stored_triangle = None
                raise
            score = self.scores(row, price)
            pivots.append(max(score, key=score.get))
            rows.append(row)
        self.stored_triangle = (rows, tuple(pivots))
        return self.stored_triangle

    def reply(self, price, trial_basis=None):
        rows, initial = self.triangle(price, trial_basis)
        differences, ratios, maxima = [], [], []
        for row in rows:
            score = self.scores(row, price)
            top = max(score, key=score.get)
            maxima.append(top)
            differences.append({s: value-score[top] for s, value in score.items()})
            pk, ps = row[top]
            denominator = abs(self.raw[pk])*ps
            ratios.append([abs(self.raw[row[s][0]])*row[s][1]/denominator
                           if s in row else F(0) for s in range(self.n)])
        truncated, self.scales, self.groups = scaled_rows(ratios, maxima, initial, differences, self.spec)
        assert abs(determinant([[row[s] for s in initial] for row in truncated])) == 1
        table, pivots, exchanges = bounded_chart(truncated, initial)
        self.counters["exact_swaps"] += exchanges
        grid = self.error/4
        rounded = [tuple(grid*((a/grid+F(1, 2))//1) for a in row) for row in table]
        return rounded, self.dual_chart(rounded, pivots), pivots, initial, exchanges


def scaled_basis(rows, scales, pivots):
    return basis_tableau([[a*d for a, d in zip(row, scales, strict=True)] for row in rows], pivots)


def check_chart(oracle, reply, scales):
    short, dual, pivots, _, _ = reply
    exact = scaled_basis(oracle.rows, scales, pivots)
    assert all(abs(a-b) <= oracle.error for row, raw in zip(short, exact, strict=True)
               for a, b in zip(row, raw, strict=True))
    exact_dual = oracle.dual_chart(exact, pivots)
    assert all(abs(a-b) <= oracle.error for row, raw in zip(dual, exact_dual, strict=True)
               for a, b in zip(row, raw, strict=True))


def checks_gadget():
    matrix = ((1, -F(3, 4), -F(3, 4), F(3, 4), 1, 0, 0),
              (0, 1, -F(3, 4), F(3, 4), 0, 1, 0),
              (0, 0, 1, F(3, 4), 0, 0, 1))
    initial_price = (-5, -5, -5, -5, 5, 5, 5)
    later_price = (-5, -5, -5, -2, 5, 5, 5)
    actual = ShadowChart(matrix, (4, 5, 6))
    previous = ColdMotherChart(matrix, (4, 5, 6))
    first = actual.reply(initial_price)
    assert first[2:] == ((3, 1, 2), (0, 1, 2), 1)
    previous.reply(initial_price)
    misses = actual.counters["mother_decodes"]
    second = actual.reply(later_price)
    assert second[2:] == ((0, 1, 2), (0, 1, 2), 0)
    assert actual.counters["mother_decodes"] == misses
    assert previous.cached_reply(later_price) is None
    for reply, price in ((first, initial_price), (second, later_price)):
        check_chart(actual, reply, [pow2(-x) for x in price])
        exact = scaled_basis(actual.rows, [pow2(-x) for x in price], reply[2])
        assert exact_labels(reply[0], reply[2], actual.eps) == exact_labels(exact, reply[2], actual.eps)
    return {"new_mother_misses": misses, "old_mother_misses_first_quote": previous.counters["mother_decodes"],
            "warm_exchange_of_terminal_basis": actual.counters["warm_triangles"]}


def checks_cold_and_components():
    cold = 0
    for sign in (-1, 1):
        oracle = ShadowChart(((1, sign*pow2(-400)),), (0,))
        try:
            oracle.reply((0, 0))
        except Restart:
            assert oracle.stored_triangle is None and oracle.counters["restarts"] == 1
        else:
            raise AssertionError("cold request should fail")
        for price in ((0, 0), (400, 0)):
            result = oracle.reply(price)
            check_chart(oracle, result, [pow2(-a) for a in price])
        assert exact_labels(result[0], result[2], oracle.eps) == (sign, sign)
        cold += oracle.counters["restarts"]

    gap = 250
    a = F(3, 4)
    small = pow2(-5*gap)
    oracle = ShadowChart(((1, 0, a, small), (0, 1, small, -a)), (0, 1))
    try:
        reply = oracle.reply((0, 0, 0, 0))
    except Restart:
        reply = oracle.reply((0, 0, 0, 0))
    assert oracle.groups[0] == oracle.groups[2] != oracle.groups[1] == oracle.groups[3]
    for offset in (-gap, 0, gap):
        scales = [F(1), pow2(offset), F(1), pow2(offset)]
        check_chart(oracle, reply, scales)
    return {"required_initial_restarts": cold, "component_shifts_checked": 3}


def checks_truncated_reference():
    rows = [[1, 0, 1], [0, 1, 1]]
    gap = 230
    scales = [(pow2(-gap), F(1), pow2(3*gap)), (F(1), pow2(-gap), pow2(3*gap))]
    for d in scales:
        assert d[0]/d[2] < pow2(-gap) and d[1]/d[2] < pow2(-gap)
    for basis in ((0, 1), (0, 2), (1, 2)):
        assert any(max(abs(a) for row in scaled_basis(rows, d, basis) for a in row) > 2
                   for d in scales)
    return {"compatible_lifts": 2, "nonrobust_reference_bases": 3}


def checks_guard_and_newton():
    rows = [[1, 0, 1], [0, 1, 1]]
    oracle = ShadowChart(rows, (0, 1))
    inside = (0, 0, -8)
    first = oracle.reply(inside, trial_basis=(0, 1))
    assert first[2:] == ((2, 1), (0, 1), 1)
    assert oracle.counters["fixed_hits"] == oracle.counters["batches"] == 1
    decodes = oracle.counters["mother_decodes"]
    other_inside = (0, 8, 0)
    warm = oracle.reply(other_inside)
    assert warm[3] == (0, 1) and oracle.counters["mother_decodes"] == decodes
    assert oracle.counters["warm_triangles"] == 1
    outside = (0, 0, -12)
    fallback = oracle.reply(outside, trial_basis=(0, 1))
    assert fallback[3] != (0, 1) and oracle.counters["cold_triangles"] == 1
    assert oracle.counters["fixed_trials"] == 2 and oracle.counters["fixed_hits"] == 1
    for reply, price in ((first, inside), (warm, other_inside), (fallback, outside)):
        check_chart(oracle, reply, [pow2(-x) for x in price])

    rng = Random(26)
    comparisons = 0
    for rank in range(1, 6):
        for _ in range(12):
            table = [[F(rng.randrange(-10, 11), rng.randrange(1, 8)) for _ in range(rank+3)]
                     for _ in range(rank)]
            pivots = rng.sample(range(rank+3), rank)
            if determinant([[row[i] for i in pivots] for row in table]):
                assert newton_chart(table, pivots) == basis_tableau(table, pivots)
                comparisons += 1
    assert comparisons >= 58
    return {"fixed_trials": 2, "fixed_hits": 1, "warm_beyond_old_maximum": 1,
            "adjugate_comparisons": comparisons}


def checks_market():
    quotes = 0
    reports = []
    for case in pooled.checks():
        oracle = ShadowChart(((1, case["slope_sign"]*F(1, 2)),), (0,))
        events = [item for item in case["events"] if "returned_price" in item]
        for event in events:
            price = event["returned_price"]
            reply = oracle.reply(price)
            assert exact_labels(reply[0], reply[2], oracle.eps) == event["actual_labels"]
            check_chart(oracle, reply, [pow2(-x) for x in price])
        quotes += len(events)
        reports.append({"quotes": len(events), **dict(oracle.counters)})
    assert quotes == 77
    return reports


def checks_schedule():
    upper = F("45.794700018")
    report = certified_schedule(SLOTS, (F("27.794660018"), F(1), F(1), F(1)),
                                F("9.00001"), F("0.00004"), upper)
    assert F(report["mixed_total"]) == upper
    assert F("45.9931")-upper == F("0.198399982")
    return report


if __name__ == "__main__":
    print(json.dumps({"gadget": checks_gadget(), "cold_and_components": checks_cold_and_components(),
                      "truncated_reference": checks_truncated_reference(), "market": checks_market(),
                      "guard_and_newton": checks_guard_and_newton(),
                      "schedule": checks_schedule()}, sort_keys=True))
