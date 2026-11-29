"""Finite original-scale square observations have no partial zero consequence.

The theorem is general.  The connected Laplacian fixture separately audits
actual cold calibration and a genuine later learning event.  An original
kernel/row-sum certificate exits before that diagnostic continuation, which
is expressly not a production solver trace.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage19.certificate_histories import cached_certificate, make_chart
from research.stage17.real_trace import dyadic_log
from research.stage20.cached_minor_escape import cache_for_table
from research.stage25.calibration import Restart
from research.stage26.basis import ShadowChart, check_chart, pow2
from research.stage31.epoch import check_original_lp, labels_of
from research.stage34.epochs import raw_rows


def natural_log_bounds(value, terms):
    assert 1 <= value <= 2
    z = (value-1)/(value+1)
    square, power, total = z*z, z, F(0)
    for i in range(terms):
        total += 2*power/(2*i+1)
        power *= square
    return total, total + 2*power/((2*terms+1)*(1-square))


@lru_cache(None)
def log_two_bounds(terms):
    return natural_log_bounds(F(2), terms)


def log2_floor_grid(value, q):
    """Certified rational interval evaluation; no floating logarithm is used."""
    value = F(value)
    assert value > 0 and q > 0
    exponent = value.numerator.bit_length()-value.denominator.bit_length()
    unit = value/pow2(exponent)
    if unit < 1:
        exponent -= 1
        unit *= 2
    assert 1 <= unit < 2
    if unit == 1:
        return exponent*q
    if unit-1 < F(1, 4*q):
        return exponent*q
    if 2-unit < F(1, 4*q):
        return (exponent+1)*q-1
    bits, terms = q.bit_length()+20, q.bit_length()//3+12
    while True:
        denominator = 1 << bits
        lo = F((unit*denominator)//1, denominator)
        hi = lo + F(1, denominator)
        lo_log = natural_log_bounds(lo, terms)[0]
        hi_log = natural_log_bounds(hi, terms)[1]
        two_lo, two_hi = log_two_bounds(terms)
        lower, upper = (q*lo_log/two_hi)//1, (q*hi_log/two_lo)//1
        if lower == upper:
            return exponent*q + lower
        bits += 32
        terms += 12


class DirectGridMother(ShadowChart):
    """The true all-small branch, with a checked fixture bound on learned logs."""

    def __init__(self, rows, basis, bound=1024):
        super().__init__(rows, basis)
        self.bound = bound

    def batch(self, rows):
        keys = dict.fromkeys([self.reference_key, *(key for row in rows for key, _ in row.values())])
        for key in keys:
            if key in self.decoded:
                continue
            magnitude = abs(self.raw[key])
            limit = len(self.learned)*self.bound + 3
            if not pow2(-limit) <= magnitude <= pow2(limit):
                # Outside the 3-neighborhood of every signed subset of the
                # previously learned logs, whose magnitudes are at most bound.
                assert pow2(-self.bound) <= magnitude <= pow2(self.bound)
                self.learned.append(key)
                self.decoded = {}
                self.stored_triangle = None
                raise Restart
            self.decoded[key] = F(log2_floor_grid(magnitude, self.q), self.q)


def positive_perturbation(variables, rows, x, known_zero=()):
    """Rows are (left_index, diagonal, {right_index: coefficient}).

    Strict feasibility, not mere weak feasibility, is required.  Keep known
    zero coordinates zero and add the same positive epsilon everywhere else.
    """
    variables, known_zero = tuple(variables), frozenset(known_zero)
    active = tuple(i for i in variables if i not in known_zero)
    assert min(x[i] for i in variables) >= 0
    assert all(x[i] == 0 for i in known_zero)
    choices = [F(1)]
    for i, diagonal, coefficients in rows:
        margin = sum(a * x[j] for j, a in coefficients.items()) - diagonal * x[i]
        assert margin > 0
        growth = diagonal * int(i not in known_zero) - sum(
            a for j, a in coefficients.items() if j not in known_zero)
        choices.append(margin / (2 * (abs(growth) + 1)))
    epsilon = min(choices)
    y = {i: x[i] + (epsilon if i in active else 0) for i in variables}
    assert epsilon > 0 and all(y[i] > 0 for i in active)
    assert all(y[i] == 0 for i in known_zero)
    assert all(diagonal*y[i] < sum(a*y[j] for j, a in coefficients.items())
               for i, diagonal, coefficients in rows)
    return epsilon, y


def connected_components(table, basis):
    n = len(table[0])
    adjacency = [set() for _ in range(n)]
    for row, head in zip(table, basis, strict=True):
        for j, value in enumerate(row):
            if value and j != head:
                adjacency[head].add(j)
                adjacency[j].add(head)
    unseen, parts = set(range(n)), []
    while unseen:
        live, stack = set(), [min(unseen)]
        while stack:
            i = stack.pop()
            if i in live:
                continue
            live.add(i)
            stack.extend(adjacency[i]-live)
        parts.append(sorted(live))
        unseen.difference_update(live)
    return parts


def cycle_laplacian(rank, epsilon):
    weights = [[F(int((j-i) % rank in (1, rank-1))) for j in range(rank)]
               for i in range(rank)]
    weights[0][1] += epsilon
    weights[1][0] += epsilon
    return [[sum(weights[i]) / 2 if i == j else -weights[i][j] / 2
             for j in range(rank)] for i in range(rank)]


def fixture():
    from types import SimpleNamespace
    rank = 4
    laplacian = cycle_laplacian(rank, pow2(-640))
    table, dual = make_chart(laplacian)
    n = 2*rank
    positive = (F(1),)*rank + (F(0),)*rank
    negative = (F(0),)*rank + (F(1),)*rank
    assert all(sum(row[j] for row in table) == positive[j] for j in range(n))
    assert all(sum(row[j] for row in dual) == negative[j] for j in range(n))
    assert all(sum(a*b for a, b in zip(row, negative, strict=True)) == 0 for row in table)
    assert all(sum(a*b for a, b in zip(row, positive, strict=True)) == 0 for row in dual)
    assert connected_components(table, tuple(range(rank))) == [list(range(n))]
    cache = cache_for_table(table, dual)
    cold_pair_exits = [cached_certificate(cache, i, {1: dual, -1: table}) for i in range(n)]
    assert all(item is None for item in cold_pair_exits)
    original_certificate = check_original_lp(table, 0, point=(1, 1, 1))
    assert original_certificate == 'primal_point'

    # Calibrated diagnostic continuation.  The exact original row sum above
    # already terminates a solver that includes this certificate check.
    chart = DirectGridMother(table, tuple(range(rank)))
    quotes, events = [], []

    def quote(price, trial=None):
        try:
            reply = chart.reply(price, trial_basis=trial)
        except Restart:
            events.append({'status': 'learn', 'price': price,
                           'mother_key': chart.learned[-1],
                           'raw_log2_if_dyadic': dyadic_log(abs(chart.raw[chart.learned[-1]]))})
            return None
        check_chart(chart, reply, chart.scales)
        labels = labels_of(chart, reply)
        item = SimpleNamespace(scales=tuple(chart.scales), labels=labels)
        quotes.append(item)
        events.append({'status': 'success', 'price': price, 'labels': labels,
                       'initial_basis': reply[3]})
        return item

    assert not chart.learned and not chart.decoded and not events
    first = quote((0,)*n)
    assert first is not None and not chart.learned
    assert first.labels == (1,)*rank + (-1,)*rank
    trial = (5, 1, 2, 3)
    depth = chart.spec.gap_budget + 100
    price = tuple(-depth if i in trial else 0 for i in range(n))
    assert quote(price, trial) is None and len(chart.learned) == 1
    assert dyadic_log(abs(chart.raw[chart.learned[-1]])) == -642
    assert quote(price, trial) is not None
    # A third actual quote returns to zero after the real reconstruction.
    assert quote((0,)*n) is not None
    assert len(quotes) == 3 and len(events) == 4

    reports = {}
    for side, witness in ((1, positive), (-1, negative)):
        squared = {i: witness[i]**2 for i in range(n)}
        all_rows = []
        prefix_results = []
        for number, observation in enumerate(quotes, 1):
            good = tuple(i for i in range(n) if observation.labels[i] == side)
            assert any(witness[i] > 0 for i in good)
            fresh = raw_rows(observation, tuple(range(n)), side)
            for row in fresh:
                assert squared[row.slot] < row.value(squared)
                all_rows.append((row.slot, F(1), dict(row.gains)))
            epsilon, candidate = positive_perturbation(range(n), all_rows, squared)
            assert all(candidate[i] > 0 for i in range(n))
            prefix_results.append({'successful_quotes': number, 'rows': len(all_rows),
                                   'strictly_positive_relaxation_point': True,
                                   'epsilon': str(epsilon),
                                   'positive_point': [str(candidate[i]) for i in range(n)],
                                   'epsilon_numerator_bits': epsilon.numerator.bit_length(),
                                   'epsilon_denominator_bits': epsilon.denominator.bit_length()})
        zero_positions = tuple(i for i in range(n) if not witness[i])
        # Every proper subset of the true zero set can be pinned to zero;
        # the remaining true zero slots still admit a strictly positive lift.
        masks = 0
        for size in range(len(zero_positions)):
            for zeros in combinations(zero_positions, size):
                epsilon, candidate = positive_perturbation(range(n), all_rows, squared, zeros)
                assert all(candidate[i] > 0 for i in range(n) if i not in zeros)
                masks += 1
        reports[str(side)] = {'prefixes': prefix_results,
                              'proper_known_zero_subsets_checked': masks,
                              'true_support': [i for i, value in enumerate(witness) if value]}
    return {'rank': rank, 'slots': n, 'single_matroid_component': list(range(n)),
            'positive_original_witness': list(map(int, positive)),
            'negative_original_witness': list(map(int, negative)),
            'cold_one_or_two_row_exit': False,
            'cold_original_row_sum_exits': True,
            'original_certificate': original_certificate,
            'paid_roots_needed_after_original_certificate_guard': 0,
            'diagnostic_events': events, 'square_observation_audit': reports,
            'decoder': 'True all-small logarithm grid with checked learned-log bound 1024',
            'production_funding_tree_trace': False}


def finite_row_tests():
    rng = Random(36)
    checked = 0
    for n in range(2, 8):
        for _ in range(30):
            x = {i: F(rng.randrange(4)) for i in range(n)}
            x[rng.randrange(n)] = F(1)
            rows = []
            for _ in range(rng.randrange(1, 12)):
                coefficients = {j: F(rng.randrange(5), 3) for j in range(n)}
                selected = next(j for j in range(n) if x[j] > 0)
                coefficients[selected] += 1
                left = rng.randrange(n)
                rhs = sum(a*x[j] for j, a in coefficients.items())
                diagonal = rhs/(2*x[left]) if x[left] else F(rng.randrange(8), 3)
                rows.append((left, diagonal, coefficients))
            zeros = tuple(i for i in range(n) if not x[i] and rng.randrange(2))
            positive_perturbation(range(n), rows, x, zeros)
            checked += 1
    return {'strict_homogeneous_systems': checked}


def grid_tests():
    rng = Random(3601)
    values = [F(rng.randrange(1, 50), rng.randrange(1, 50)) for _ in range(40)]
    values.extend(pow2(e)*(1+sign*pow2(-128))
                  for e in (-7, 0, 9) for sign in (-1, 0, 1))
    checked = 0
    for value in values:
        for q in (1, 2, 4, 16, 64):
            answer = log2_floor_grid(value, q)
            assert pow2(answer) <= value**q < pow2(answer+1)
            checked += 1
    return {'logarithm_grid_checked_by_original_rational_powers': checked}


def checks():
    return {'finite_row_perturbations': finite_row_tests(), 'exact_logarithm_grid': grid_tests(),
            'connected_real_lp': fixture(), 'general_root_exponent_reduced': False}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
