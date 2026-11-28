"""Exact Laurent representations of normalized charts and their search budgets."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from math import ceil, factorial, prod
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage27.width import forest_normalize
from research.stage27.rates import FLOW_SLACK, decimal9, schedule
from research.stage28.rates import combined_rates


def encode(chart, n):
    """Record signed powers. The theory uses an ordered dictionary of scalar keys."""
    magnitudes = {max(abs(x), 1 / abs(x)) for row in chart for x in row if x}
    powers = {}
    bases = []
    for value in sorted(magnitudes - {1}):
        if value in powers:
            continue
        variable = len(bases)
        bases.append(value)
        current = F(1)
        for exponent in range(1, n*n + 1):
            current *= value
            if current in magnitudes:
                powers.setdefault(current, (variable, exponent))

    def entry(x):
        if not x:
            return None
        exponents = [0] * len(bases)
        if abs(x) != 1:
            variable, exponent = powers[max(abs(x), 1 / abs(x))]
            exponents[variable] = exponent if abs(x) > 1 else -exponent
        return (1 if x > 0 else -1), tuple(exponents)

    return tuple(bases), [[entry(x) for x in row] for row in chart]


def minor(entries, rows, cols):
    terms = Counter()
    for perm in permutations(range(len(cols))):
        factors = [entries[row][cols[col]] for row, col in zip(rows, perm)]
        if None in factors:
            continue
        inversions = sum(i > j for pos, i in enumerate(perm) for j in perm[pos+1:])
        exponents = tuple(map(sum, zip(*(x[1] for x in factors))))
        terms[exponents] += (-1)**inversions * prod(x[0] for x in factors)
    return {index: value for index, value in terms.items() if value}


def exact_minor(chart, rows, columns):
    # Fractional elimination is independent of the expansion in the parameters.
    a = [[chart[i][j] for j in columns] for i in rows]
    result = F(1)
    for j in range(len(rows)):
        pivot = next((i for i in range(j, len(rows)) if a[i][j]), None)
        if pivot is None:
            return F(0)
        if pivot != j:
            a[pivot], a[j] = a[j], a[pivot]
            result = -result
        result *= a[j][j]
        for i in range(j + 1, len(rows)):
            scale = a[i][j] / a[j][j]
            for c in range(j+1, len(rows)):
                a[i][c] -= scale * a[j][c]
    return result


def study_charts():
    r, s = 4, 5
    n = r + s
    scales = (F(2)**300, F(3)**111)
    samples = [
        [[(-1)**(i*j)*scales[0]**(i*j) for j in range(s)] for i in range(r)],
        [[(scales[(i+j) % 2]**((1 if (i,j) == (1,2) else i*j)*(-1)**j))
          if (i,j) != (2,2) else 0
          for j in range(s)] for i in range(r)],
        [[F(9,7)**(i*i + j) * F(-1)**(i*j) for j in range(s)] for i in range(r)],
    ]
    result = []
    for raw in samples:
        chart = forest_normalize(raw)
        bases, coded = encode(chart, n)
        evaluated = 0
        for order in range(1, min(r, s)+1):
            for rows in combinations(range(r), order):
                for columns in combinations(range(s), order):
                    terms = minor(coded, rows, columns)
                    assert sum(map(abs, terms.values())) <= factorial(order)
                    assert all(abs(e) <= order*n*n for ix in terms for e in ix)
                    value = sum(c*prod(b**e for b,e in zip(bases, ix))
                                for ix,c in terms.items())
                    assert value == exact_minor(chart, rows, columns)
                    evaluated += 1
        result.append({'generators': len(bases), 'checked_minors': evaluated})
    assert [case['generators'] for case in result] == [1, 2, 0]
    return result


def rate_cases():
    rates = combined_rates()
    budgets = {}
    # Each row uses the deterministic bit market. Both clocks can run it.
    for name, alpha, slots in [('fixed', 0, (7,)), ('linear', 1, (7,6))]:
        b = 2*alpha
        outer = max(1, alpha)
        quotas = [F(row['quota']) for row in schedule('mixed', slots, rates)['rows']]
        prefix = F(0)
        total = F(89,4)
        for k, q in zip(slots, quotas):
            blocks = ceil(8*q/FLOW_SLACK)
            ell = q/blocks
            half = ceil(F(k+1,2))
            local = max(k+b+FLOW_SLACK, k+1+(k+1)*ell, 2+b+2*ell,
                        b+1+half+half*ell, k+b, 1+b, F(8))
            prefix += q
            total = max(total, outer+b+prefix+local)
        # Explicit ceilings are independent of integer artifacts in ell.
        ceiling = ceil(total*10**9) * F(1,10**9)
        budgets[name] = {'complete_searches_per_epoch_exponent': b,
                         'all_epochs_exponent': outer,
                         'total_both_models': decimal9(ceiling)}
    return budgets


if __name__ == '__main__':
    print(json.dumps({'charts': study_charts(), 'budgets': rate_cases()}))
