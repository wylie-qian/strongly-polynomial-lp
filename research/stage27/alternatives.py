"""Exact small checks for the calibrated monotone nonexpansive oracle."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path
from random import Random
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / 'research/stage16')]
from research.stage17.real_trace import bounded_vertices, cofactors, dyadic_log, pow2
from research.stage25.calibration import Restart, exact_labels
from research.stage26.basis import ShadowChart
from research.stage26.support import verify_lp


def clip(value, lower, upper):
    return max(lower, min(upper, value))


def directed_distance(point, other):
    return max((0, *(x-y for x, y in zip(point, other, strict=True))))


def repair(point, estimated, history, limit):
    lower = [-limit]*len(estimated)
    upper = [limit]*len(estimated)
    for previous, value in history:
        backward = directed_distance(previous, point)
        forward = directed_distance(point, previous)
        lower = [max(a, v-backward) for a, v in zip(lower, value, strict=True)]
        upper = [min(b, v+forward) for b, v in zip(upper, value, strict=True)]
    assert all(a <= b for a, b in zip(lower, upper, strict=True))
    value = tuple(clip(x, a, b) for x, a, b in zip(estimated, lower, upper, strict=True))
    history.append((tuple(point), value))
    return value


def oriented_circuits(rows, width):
    if not rows:
        return ()
    result = set()
    for fixed in combinations(range(width), len(rows)-1):
        circuit = tuple(cofactors(rows, fixed))
        leader = next((abs(a) for a in circuit if a), 0)
        if leader:
            support = tuple(a/leader for a in circuit)
            result.add(support)
            result.add(tuple(-a for a in support))
    return tuple(sorted(result))


def true_sides(groups, width):
    sides = [0]*width
    for h, circuits in zip((1, -1), groups, strict=True):
        for circuit in circuits:
            if min(circuit) >= 0:
                for i, a in enumerate(circuit):
                    if a > 0:
                        assert sides[i] in (0, h)
                        sides[i] = h
    assert all(sides)
    return tuple(sides)


def logarithmic_widths(circuits, price, side, penalty, floor):
    widths = [-floor]*len(price)
    for circuit in circuits:
        scaled_logs = {i: dyadic_log(abs(a))-side*price[i]
                       for i, a in enumerate(circuit) if a}
        largest = max(log+(penalty if circuit[i] < 0 else 0) for i, log in scaled_logs.items())
        for i, log in scaled_logs.items():
            if circuit[i] > 0:
                widths[i] = max(widths[i], log-largest)
    return tuple(widths)


def exact_map(groups, price, floor, penalty, limit):
    plus = logarithmic_widths(groups[0], price, 1, penalty, floor)
    minus = logarithmic_widths(groups[1], price, -1, penalty, floor)
    return tuple(clip(p+F(a-b, 2), -limit, limit) for p, a, b in zip(price, plus, minus, strict=True))


def box_widths(chart, width, epsilon):
    return tuple(map(max, zip(*bounded_vertices(chart, width, -epsilon, F(1)))))


def rounded_log(width, floor):
    lower, upper = 0, floor
    while lower < upper:
        exponent = (lower+upper)//2
        if width >= pow2(-exponent):
            upper = exponent
        else:
            lower = exponent+1
    return -lower


def estimate(short_charts, price, floor, penalty, limit):
    epsilon = pow2(-penalty)
    logs = [tuple(rounded_log(w, floor) for w in box_widths(rows, len(price), epsilon))
            for rows in short_charts]
    return tuple(clip(p+(a-b)//2, -limit, limit)
                 for p, a, b in zip(price, *logs, strict=True))


def original_known(positive, negative):
    evidence = {}
    for side, rows in ((1, positive), (-1, negative)):
        for row in rows:
            if min(row) >= 0:
                for i, a in enumerate(row):
                    if a > 0:
                        assert evidence.get(i, side) == side
                        evidence[i] = side
    return evidence


def check_lp_certificate(rows, groups, target, side):
    pivot = next(i for i, row in enumerate(rows) if row[target])
    fixed = tuple(a/rows[pivot][target] for a in rows[pivot])
    free = next(row for i, row in enumerate(rows) if i != pivot)
    free = tuple(a-free[target]*b for a, b in zip(free, fixed, strict=True))
    others = tuple(i for i in range(len(fixed)) if i != target)
    witness = next(c for c in groups[(1-side)//2] if min(c) >= 0 and c[target] > 0)
    witness = [witness[i]/witness[target] for i in (target, *others)]
    return verify_lp([[-free[i]] for i in others], [fixed[i] for i in others], 1, side, witness)


def check_actual_charts():
    n = 4
    log_slots = (2*n-1).bit_length()
    floor = 64*log_slots
    penalty = 4*floor
    precision = 16*floor
    hidden = 5*floor
    limit = 4*hidden+floor
    positive = ((F(1), F(0), pow2(-hidden), F(0)), (F(0), F(1), F(-1), pow2(hidden)))
    negative = ((-pow2(-hidden), F(1), F(1), F(0)), (F(0), -pow2(hidden), F(0), F(1)))
    counts = Counter()
    results = []
    for side, rows, dual, pivots in ((1, positive, negative, (0, 1)),
                                    (-1, negative, positive, (2, 3))):
        with patch('research.stage25.calibration.precision',
                   return_value=(F(1, 1000*n), pow2(-precision), pow2(-precision-8))):
            chart = ShadowChart(rows, pivots)
        known = original_known(rows, dual)
        assert known == {0: side, 2: side}
        target, free = 1, 3
        groups = (oriented_circuits(rows, n), oriented_circuits(dual, n))
        assert true_sides(groups, n) == (side,)*n

        def run_query(price):
            short, short_dual, final_pivots, _, _ = chart.reply(price)
            counts['successful_actual_quotes'] += 1
            approx = estimate((short, short_dual), price, floor, penalty, limit)
            reference = exact_map(groups, price, floor, penalty, limit)
            assert max(abs(a-b) for a, b in zip(approx, reference, strict=True)) <= log_slots+5
            return approx, exact_labels(short, final_pivots, chart.eps), reference

        while True:
            try:
                initial = run_query((0, 0, 0, 0))
                break
            except Restart:
                counts['actual_restarts'] += 1
        if initial[1][target] != side:
            counts['wrong_initial_labels'] += 1

        while True:
            lower, upper = -limit, limit
            history = []
            try:
                while lower <= upper:
                    middle = (lower+upper)//2
                    price = (known[0]*limit, 0, known[2]*limit, middle)
                    approx, labels, reference = run_query(price)
                    answer, = repair((middle,), (approx[free],), history, limit)
                    counts['integer_repairs'] += 1
                    assert abs(answer-reference[free]) <= log_slots+5
                    if answer == middle:
                        assert abs(reference[free]-middle) < floor/2
                        assert labels[target] == side and approx[target]*side > 0
                        certificate = check_lp_certificate(rows, groups, target, side)
                        results.append({'side': side, 'outcome': certificate,
                                        'bisection_successes_in_final_epoch': len(history)})
                        break
                    if answer > middle:
                        lower = middle+1
                    else:
                        upper = middle-1
                else:
                    raise AssertionError('integer fixed point not found')
                break
            except Restart:
                counts['actual_restarts'] += 1

    assert counts['wrong_initial_labels'] > 0
    return dict(counts), results


def check_signed_widths():
    groups = (
        (oriented_circuits(((1, 0, 1), (0, 1, -1)), 3),
         oriented_circuits(((-1, 1, 1),), 3)),
        (oriented_circuits(((1, -F(1, 4), 0),), 3),
         oriented_circuits(((F(1, 4), 1, 0), (0, 0, 1)), 3)),
    )
    checks = 0
    for positive, negative in groups:
        for price in product((-7, -2, 0, 3, 8), repeat=3):
            for side, circuits in ((1, positive), (-1, negative)):
                for i, width in enumerate(logarithmic_widths(circuits, price, side, 4, 40)):
                    direct = F(0)
                    for u in circuits:
                        if u[i] > 0:
                            scaled = [a*pow2(-side*p) for a, p in zip(u, price, strict=True)]
                            direct = max(direct, scaled[i]/max(max(a, -16*a) for a in scaled))
                    assert pow2(width) == max(direct, pow2(-40))
                    checks += 1
    return checks


def check_repair():
    rng = Random(27)
    points = list(product(range(-4, 5), repeat=3))
    originals = {
        p: (clip(min(p[0]+2, p[2]-1), -4, 4), clip(max(p[1]-2, p[0]), -4, 4), p[2])
        for p in points
    }
    history = []
    for point in rng.sample(points, 140):
        estimate_here = [a+rng.randint(-2, 2) for a in originals[point]]
        value = repair(point, estimate_here, history, 4)
        assert max(abs(a-b) for a, b in zip(value, originals[point], strict=True)) <= 2
    for point, value in history:
        for other, previous in history:
            assert max(a-b for a, b in zip(value, previous, strict=True)) <= directed_distance(point, other)
    return len(history), len(history)**2


def check_slow_map():
    floor = 16
    penalty = 4*floor
    hidden = 100*floor
    ratio = pow2(-hidden)
    groups = (((F(1), ratio), (F(-1), -ratio)), ((-ratio, F(1)), (ratio, F(-1))))
    expected = (hidden-penalty-floor)//floor
    price = (0, 0)
    for step in range(1, expected+1):
        price = exact_map(groups, price, floor, penalty, 4*hidden)
        assert price == (step*floor//2, -step*floor//2)
    return expected


def completed_cover(time):
    ready = []

    def visit(start, size):
        if start >= time:
            return
        end = start+size
        if size == 1 or end+size <= time:
            ready.append((start, end))
            return
        half = size//2
        visit(start, half)
        visit(start+half, half)

    visit(0, 1 << (time-1).bit_length())
    return ready


def check_completed_cover():
    for time in range(1, 4097):
        cover = completed_cover(time)
        levels = Counter(end-start for start, end in cover)
        assert max(levels.values()) <= 3
        assert cover[0][0] == 0 and cover[-1][-1] == time
        assert all(left[1] == right[0] for left, right in zip(cover, cover[1:]))
        assert all(end-start == 1 or end+(end-start) <= time for start, end in cover)
    return time


if __name__ == '__main__':
    counters, lp_outputs = check_actual_charts()
    history, inequalities = check_repair()
    print(json.dumps({'actual_calibration': counters, 'LP_outputs': lp_outputs,
                      'signed_widths': check_signed_widths(), 'integer_feedback': history,
                      'directed_history_inequalities': inequalities,
                      'slow_exact_iterations': check_slow_map(),
                      'delayed_cover_prefixes': check_completed_cover()}, indent=2))
