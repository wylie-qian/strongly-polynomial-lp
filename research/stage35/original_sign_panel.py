"""Sign changes preserve genuine mother learning but defeat cold two-row exits.

The exact cold trajectory uses Stage34's dominant-scale fixture decoder, not
the full large-constant paper decoder. Prices are permitted fixed-basis trials,
not asserted to be production funding-tree outputs. Every original certificate
is checked before the trace is interpreted as a hardness example.
"""

from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage15.check_cactus import basis_tableau
from research.stage17.check_matrix_progress import dual_chart
from research.stage19.certificate_histories import make_chart, cached_certificate
from research.stage20.cached_minor_escape import cache_for_table
from research.stage25.calibration import determinant, Restart
from research.stage26.basis import check_chart, pow2
from research.stage31.epoch import labels_of, check_original_lp
from research.stage34.epochs import DominantScaleChart


def signed_panel(rank, columns, powers):
    """The last row/column are the unperturbed anchors."""
    sigma = (1,) + (-1,) * (rank - 2) + (1,)
    rho = (1,) + (-1,) * (columns - 2) + (1,)
    positive = tuple(tuple(1 + pow2(-powers[i, j]) if (i, j) in powers else F(1)
                           for j in range(columns)) for i in range(rank))
    switched = tuple(tuple(sigma[i] * positive[i][j] * rho[j]
                           for j in range(columns)) for i in range(rank))
    return positive, switched, sigma, rho


def two_row_exit(table, basis):
    dual, _ = dual_chart(table, basis, len(table[0]))
    cache = cache_for_table(table, dual)
    return tuple(cached_certificate(cache, target, {1: dual, -1: table})
                 for target in range(len(table[0])))


def all_two_by_two_positive(matrix):
    rank, columns = len(matrix), len(matrix[0])
    return all(matrix[i][j] * matrix[h][k] > matrix[i][k] * matrix[h][j]
               for i, h in combinations(range(rank), 2)
               for j, k in combinations(range(columns), 2))


def check_sign_identity():
    counts = {'full_minor_identities': 0, 'positive_two_minors': 0,
              'cold_targets_without_one_or_two_row_exit': 0}
    for rank, columns in ((3, 3), (3, 4), (4, 3), (4, 4), (5, 3)):
        # This finite algebraic batch only needs TP2, not separated learning.
        powers = {pair: 16 + 8 * k for k, pair in enumerate(
            product(range(rank - 1), range(columns - 1)))}
        unsigned, signed, sigma, rho = signed_panel(rank, columns, powers)
        assert all_two_by_two_positive(unsigned)
        counts['positive_two_minors'] += (rank * (rank-1) * columns * (columns-1)) // 4
        utable, _ = make_chart(unsigned)
        stable, _ = make_chart(signed)
        tau = (*sigma, *rho)
        row_factor = product_value(sigma)
        for basis in combinations(range(rank + columns), rank):
            du = determinant([[row[j] for j in basis] for row in utable])
            ds = determinant([[row[j] for j in basis] for row in stable])
            assert ds == row_factor * product_value(tau[j] for j in basis) * du
            counts['full_minor_identities'] += 1
        exits = two_row_exit(stable, tuple(range(rank)))
        assert all(item is None for item in exits)
        counts['cold_targets_without_one_or_two_row_exit'] += len(exits)
    return counts


def product_value(values):
    result = 1
    for value in values:
        result *= value
    return result


def cold_learning_trace():
    rank = columns = 3
    powers = dict(zip(product(range(2), repeat=2), (128, 512, 2048, 8192), strict=True))
    unsigned, signed, sigma, rho = signed_panel(rank, columns, powers)
    unsigned_table, _ = make_chart(unsigned)
    table, dual = make_chart(signed)
    original_basis = tuple(range(rank))
    cold_exits = two_row_exit(table, original_basis)
    assert all(item is None for item in cold_exits)
    charts = (DominantScaleChart(unsigned_table, original_basis),
              DominantScaleChart(table, original_basis))
    events = []
    zero = (0,) * (rank + columns)
    cold = [chart.reply(zero) for chart in charts]
    for chart, reply in zip(charts, cold, strict=True):
        check_chart(chart, reply, chart.scales)
        assert not chart.learned and reply[3] == original_basis
    assert charts[0].decoded == charts[1].decoded
    assert tuple(charts[0].scales) == tuple(charts[1].scales)
    cold_labels = labels_of(charts[1], cold[1])
    cumulative = cache_for_table(table, dual)
    events.append({'price': zero, 'status': 'success', 'labels': cold_labels,
                   'initial_basis': cold[1][3], 'original_two_row_exit': False})

    limit = 2 * (charts[0].spec.cutoff + 10) * 16 ** len(powers)
    for number, ((i, j), power) in enumerate(powers.items(), 1):
        basis = tuple(rank + j if k == i else k for k in range(rank))
        price = tuple(-limit if k in basis else 0 for k in range(rank + columns))
        learned = []
        for chart in charts:
            try:
                chart.reply(price, trial_basis=basis)
            except Restart:
                assert len(chart.learned) == number
                assert chart.matches(chart.anchors[-1][0], pow2(-power))
                learned.append(chart.learned[-1])
            else:
                raise AssertionError('expected a genuine raw mother rejection')
        assert learned[0] == learned[1]
        events.append({'price': price, 'status': 'learn', 'mother_key': learned[1],
                       'leading_true_log2': -power})
        replies = [chart.reply(price, trial_basis=basis) for chart in charts]
        for chart, reply in zip(charts, replies, strict=True):
            check_chart(chart, reply, chart.scales)
            assert reply[3] == basis and len(chart.learned) == number
        assert charts[0].decoded == charts[1].decoded
        assert tuple(charts[0].scales) == tuple(charts[1].scales)
        current = basis_tableau(table, basis)
        exits = two_row_exit(current, basis)
        current_dual, _ = dual_chart(current, basis, rank + columns)
        cumulative.extend(cache_for_table(current, current_dual))
        accumulated = [cached_certificate(cumulative, target, {1: dual, -1: table})
                       for target in range(rank + columns)]
        events.append({'price': price, 'status': 'success',
                       'labels': labels_of(charts[1], replies[1]),
                       'initial_basis': basis,
                       'targets_with_current_one_or_two_row_exit':
                           [t for t, item in enumerate(exits) if item is not None],
                       'targets_with_accumulated_one_or_two_row_exit':
                           [t for t, item in enumerate(accumulated) if item is not None]})

    # Important escape: this small panel is NOT a counterexample to the whole
    # original-certificate portfolio. All-tail elimination resolves it at once.
    tail_basis = tuple(range(rank, rank + columns))
    tail_table = basis_tableau(table, tail_basis)
    tail_dual, _ = dual_chart(tail_table, tail_basis, rank + columns)
    assert all(min(row) >= 0 for row in tail_dual)
    witness = tuple(sum(row[j] for row in tail_dual) for j in range(rank + columns))
    assert min(witness) > 0
    assert all(sum(a*b for a, b in zip(row, witness, strict=True)) == 0 for row in table)
    multiplier = (F(0), *witness[1:])
    original = check_original_lp(table, 0, y=multiplier)
    assert original == 'farkas_multiplier'
    return {'rank': rank, 'slots': rank + columns, 'row_signs': sigma,
            'column_signs': rho, 'events': events,
            'cold_success_from_empty_history': True,
            'signed_and_unsigned_mother_decodings_identical': True,
            'learning_events_separated_by_successes': len(powers),
            'cold_one_or_two_original_rows_exit': False,
            'all_tail_original_basis_exits_immediately': True,
            'all_tail_original_certificate': original,
            'production_funding_tree_trace': False,
            'decoder': 'Stage34 dominant-scale exact fixture, reduced parameters'}


def checks():
    return {'minor_and_cold_cache': check_sign_identity(),
            'real_cold_learning': cold_learning_trace(),
            'general_root_budget_improvement_proved': False}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
