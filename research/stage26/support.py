"""Check support-dependent tree schedules and the exact witness that ends a trial."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import ceil
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'research' / 'stage16'))
sys.path.insert(0, str(ROOT))
from check_lp import binary_inequalities, kernel, positive_circuits, solve_equalities
from research.stage25.charge import TREES, certify
from research.stage25.rates import certified_schedule


def schedule(theta):
    slots = (7, 6, 5, 4)
    tail_credit = sum(1 / TREES[k].exponent for k in slots[1:])
    granularity = 10**9
    first = F(1 + (granularity * TREES[7].exponent * (theta - tail_credit)) // 1,
              granularity)
    assert first > 0
    quotas = [first, F(1), F(1), F(1)]
    prefix = F(4)
    credit = F(0)
    total = F(89, 4)
    peak = F(81, 4)
    counts = []
    for k, quota in zip(slots, quotas, strict=True):
        blocks = ceil((k + 1) * quota / F('0.00004'))
        counts.append(blocks)
        unit = k + 5 + (k + 1) * quota / blocks
        assert k + 5 < unit <= k + 5 + F('0.00004')
        prefix += quota
        credit += quota / TREES[k].exponent
        total = max(total, 2 + prefix + unit)
        peak = max(peak, unit)
    total = max(total, 2 + prefix + F('9.00001'))
    assert credit > theta and total == 18 + first + F('0.00004') and peak < 23
    return {'theta': str(theta), 'quotas': list(map(str, quotas)), 'blocks': counts,
            'leaf_credit': str(credit), 'quotes_per_epoch': str(prefix),
            'both_total': str(total), 'worst_quote': str(peak)}


@lru_cache(maxsize=None)
def true_side(rows, dimension):
    """Ground truth for the experiment only. The adaptive algorithm never asks for s*."""
    outcome = []
    for side, equations in ((1, rows), (-1, kernel(rows, dimension))):
        sizes = [len(support) for support, _ in positive_circuits(equations, dimension)
                 if 0 in support]
        if sizes:
            outcome.append((side, min(sizes)))
    assert len(outcome) == 1
    return outcome[0]


def restricted(rows, indices):
    return tuple(tuple(row[i] for i in indices) for row in rows)


def try_homogeneous(rows, width, budget, flip):
    """Allow an adversary to flip underbudget decisions; accept only an exact original witness."""
    sizes = []
    flips = 0

    def answer(equations, dimension):
        nonlocal flips
        side, size = true_side(equations, dimension)
        sizes.append(size)
        if size > budget and flip(len(sizes)):
            flips += 1
            return -side
        return side

    side = answer(rows, width)
    equations = rows if side == 1 else kernel(rows, width)
    active = tuple(range(width))
    for j in range(1, width):
        trial = tuple(i for i in active if i != j)
        if answer(restricted(equations, trial), len(trial)) > 0:
            active = trial
    line = kernel(restricted(equations, active), len(active))
    witness = None
    if len(line) == 1 and line[0][0]:
        candidate = [F(0)] * width
        for i, x in zip(active, line[0], strict=True):
            candidate[i] = x / line[0][0]
        if min(candidate) >= 0 and all(sum(a*b for a, b in zip(row, candidate)) == 0
                                       for row in equations):
            witness = candidate
    return side, witness, max(sizes), flips


def ceil_quarter_power(dimension, numerator):
    s = 1
    while s**4 < dimension**numerator:
        s += 1
    return s


def verify_lp(matrix, rhs, variables, side, witness):
    assert witness[0] == 1
    if side == 1:
        x = solve_equalities(matrix, [b - s for b, s in zip(rhs, witness[1:])], variables)
        assert all(sum(a * v for a, v in zip(row, x)) <= b for row, b in zip(matrix, rhs))
        return 'feasible'
    y = witness[1:]
    assert all(sum(row[j] * v for row, v in zip(matrix, y)) == 0 for j in range(variables))
    assert min(y, default=0) >= 0 and sum(b*v for b, v in zip(rhs, y)) == -1
    return 'infeasible'


def check_retries():
    cases = list(binary_inequalities()) + [
        ([], [], 2, 'feasible'), ([[]], [-2], 0, 'infeasible'),
        ([[1, 2], [-2, 1], [1, -1]], [3, 1, -1], 2, 'feasible'),
        ([[1, 2], [-2, 1], [1, -3]], [-1, -1, -1], 2, 'infeasible'),
        ([[1], [-1], [2], [-2], [3]], [0, 1, 0, 2, 0], 1, 'feasible')]
    counts = Counter()
    for matrix, rhs, variables, expected in cases:
        width = len(rhs) + 1
        generators = [[1, *rhs], *[[0, *(-row[j] for row in matrix)] for j in range(variables)]]
        rows = tuple(map(tuple, kernel(generators, width)))
        _, w, s_star, _ = try_homogeneous(rows, width, width, lambda _: False)
        assert w is not None
        for policy in (lambda _: True, lambda j: j % 2 == 0, lambda j: j % 2 == 1):
            counts['adversarial_recoveries'] += 1
            for n in (1, 2, 3, 4):
                budget = ceil_quarter_power(width, n)
                sign, cert, _, flips = try_homogeneous(rows, width, budget, policy)
                counts['underbudget_flips'] += flips
                if cert is not None:
                    assert verify_lp(matrix, rhs, variables, sign, cert) == expected
                    counts[expected] += 1
                    if budget < s_star:
                        counts['verified_before_guaranteed_budget'] += 1
                    break
                counts['rejected_trials'] += 1
                assert budget < s_star
            else:
                raise AssertionError('full budget failed')
    assert counts['rejected_trials'] and counts['verified_before_guaranteed_budget']
    return {'lp_instances': len(cases), **dict(counts)}


def check_dense():
    results = []
    for n, rank in ((4, 2), (6, 3), (8, 4)):
        rows = [[j**a for j in range(n)] for a in range(rank)]
        side, smallest = true_side(tuple(map(tuple, kernel(rows, n))), n)
        assert (side, smallest) == (1, n - rank + 1)
        results.append({'coordinates': n, 'rank': rank, 'minimum_target_support': smallest})
    return results


def check_rejected_deletion():
    results = []
    for n in (4, 6, 8):
        trial = [i for i in range(n) if i != 1]
        unit = [int(j == 1) for j in range(n)]
        normal = [1 - e for e in unit]
        generators = kernel([unit, normal], n) + [[int(j in (0, 1)) for j in range(n)]]
        equations = tuple(map(tuple, kernel(generators, n)))
        assert true_side(equations, n) == (1, 2)
        assert true_side(restricted(equations, trial), n - 1) == (-1, n - 1)
        results.append({'coordinates': n, 'original': 2, 'rejected_deletion': n - 1})
    return results


def checks():
    for k in (7, 6, 5, 4):
        certify(TREES[k])
    schedules = [schedule(F(j, 4)) for j in range(1, 5)]
    assert [F(case['both_total']) for case in schedules] == list(map(F, (
        '22.912950018', '30.540200018', '38.167450018', '45.794700018')))
    quote_first = {}
    for slots, quotas, upper in (
        ((7, 6), (F('29.519122969'), F(1)), F('47.519162969')),
        ((7,), (F('30.509000001'),), F('48.509040001')),
    ):
        result = certified_schedule(slots, quotas, F('9.00001'), F('0.00004'), upper)
        assert F(result['queries_per_epoch']) < F('34.528231')
        assert F(result['mixed_total']) <= upper < F('49.528231')
        quote_first['-'.join(map(str, slots))] = result
    return {'schedules': schedules, 'certificate_trials': check_retries(),
            'quote_first': quote_first, 'vandermonde': check_dense(),
            'rejected_deletion': check_rejected_deletion()}


if __name__ == '__main__':
    print(json.dumps(checks(), indent=2))
