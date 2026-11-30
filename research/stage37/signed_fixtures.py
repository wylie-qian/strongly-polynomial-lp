"""Real cold examples for the completed signed gain-graph certificates.

The original cheap portfolio is tested explicitly. A separate Stage34 repair
at a larger precision does exit; this file does not call that a failed solver.
The only actual calibration quote is zero, reached from the empty history.
"""

from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
import json
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage15.check_cactus import basis_tableau, independent_rows
from research.stage17.check_frontier import graph_support, complementary_signs
from research.stage17.check_matrix_progress import dual_chart
from research.stage19.certificate_histories import cached_certificate, make_chart
from research.stage20.cached_minor_escape import cache_for_table
from research.stage25.calibration import Restart
from research.stage26.basis import check_chart, scaled_basis
from research.stage34.alternative import bounded_chart, kernel_support, witness
from research.stage36.labels import box_program, max_lp, paired, precision
from research.stage36.repair import coverage_coefficients
from research.stage36.roots import DirectGridMother
from research.stage37.signed import certify, network_matrix


def near_critical_arcs(height):
    delta = F(1, 1 << height)
    a = (F(8), F(1, 2), F(1, 2), F(1, 8), F(4), F(4),
         F(1, 8), F(1), F(1, 8), F(4))
    gain = (F(1, 4), F(1, 2), F(1, 8), 16*(1+delta), F(1, 2),
            F(1, 4), F(1, 2), F(1, 8), F(1, 2), F(1, 8))
    return tuple((i, (i+d) % 5, a[2*i+d-1], a[2*i+d-1]*gain[2*i+d-1])
                 for i in range(5) for d in (1, 2))


def subdivide(arcs, length):
    rank, result = 5, []
    for source, target, a, b in arcs:
        vertices = [source, *range(rank, rank+length-1), target]
        rank += length-1
        for j in range(length):
            result.append((vertices[j], vertices[j+1],
                           a if j == length-1 else F(1), b if j == 0 else F(1)))
    return rank, result


def original_checks(matrix, basis_checks=False):
    positive, negative = make_chart(matrix)
    r, n = len(positive), len(positive[0])
    cache = cache_for_table(positive, negative)
    old_exit = cached_certificate(cache, 0, {1: negative, -1: positive})
    assert old_exit is None
    negative_graph = tuple(tuple(-matrix[i][j] for i in range(r))
                           for j in range(n-r))
    graph_records = []
    for side, graph in ((1, matrix), (-1, negative_graph)):
        for name, seed in (('one', [F(1)]*len(graph)),
                           ('rowmax', [F(1)/max(map(abs, row)) for row in graph])):
            answer = graph_support(graph, seed)
            assert not any(answer)
            graph_records.append({'side': side, 'seed': name,
                                  'nonzero_original_witness_found': False})
    assert complementary_signs(matrix) is None
    assert complementary_signs(negative_graph) is None
    report = {'dimension': n, 'rank': r, 'original_one_or_two_row_target_exit': False,
              'fixed_seed_checks': graph_records,
              'both_one_sided_eliminations_leave_a_residual': True}
    if basis_checks:
        first_tail = tuple(range(r, 2*r))
        assert basis_tableau(positive, first_tail) is None
        chosen = []
        for j in range(r, n):
            columns = [tuple(row[k] for row in positive) for k in (*chosen, j)]
            if len(independent_rows(columns)) > len(chosen):
                chosen.append(j)
            if len(chosen) == r:
                break
        basis_records = []
        for name, basis in (('greedy_tail', tuple(chosen)),
                            ('bounded_positive', bounded_chart(positive, n).basis)):
            table = basis_tableau(positive, basis)
            dual, _ = dual_chart(table, basis, n)
            cache.extend(cache_for_table(table, dual))
            found = cached_certificate(cache, 0, {1: negative, -1: positive})
            assert found is None
            basis_records.append({'kind': name, 'basis': basis,
                                  'cumulative_one_or_two_row_target_exit': False})
        opposite_chart = bounded_chart(negative, n)
        back, _ = dual_chart(opposite_chart.rows, opposite_chart.basis, n)
        cache.extend(cache_for_table(back, opposite_chart.rows))
        found = cached_certificate(cache, 0, {1: negative, -1: positive})
        assert found is None
        basis_records.append({'kind': 'bounded_negative', 'basis': opposite_chart.basis,
                              'cumulative_one_or_two_row_target_exit': False})
        report.update(first_tail_block_singular=True, additional_original_bases=basis_records)
    return report, positive, negative, cache


def condition_witness(positive, height):
    delta = F(1, 1 << height)
    n = len(positive[0])
    cycle = [F(0)]*n
    cycle[1] = delta
    for j, value in ((5+3, F(1, 2)), (5+6, F(1)), (5+9, F(1, 4))):
        cycle[j] = value
    fundamental = [F(0)]*n
    fundamental[1], fundamental[3], fundamental[8] = 2*(1+delta), -F(1, 8), F(1)
    for vector in (cycle, fundamental):
        assert all(sum(a*b for a, b in zip(row, vector, strict=True)) == 0 for row in positive)
        support = tuple(i for i, value in enumerate(vector) if value)
        kernel = kernel_support(positive, support)
        assert len(kernel) == 1 and all(kernel[0])
    product = abs(cycle[8]/cycle[1])*abs(fundamental[1]/fundamental[8])
    assert product == (1+delta)/delta
    return {'circuits': [cycle, fundamental], 'coordinates': [1, 8],
            'scaling_invariant_ratio_product': product,
            'kappa_star_lower_bound_squared': product}


class ColdExactGrid(DirectGridMother):
    """Fresh current-max triangles; exact true-log reference grid, not LLL."""

    def triangle(self, price, trial_basis=None):
        self.stored_triangle = None
        self.spec = replace(self.spec, gap_budget=0)
        return super().triangle(price, None)


def actual_zero(matrix, cache):
    positive, negative = make_chart(matrix)
    rank, n = len(positive), len(positive[0])
    zero = (0,)*n
    events = []
    with patch('research.stage25.calibration.precision', precision):
        chart = ColdExactGrid(positive, tuple(range(rank)), bound=1024)
        assert not chart.learned and not chart.decoded
        while True:
            try:
                reply = chart.reply(zero)
            except Restart:
                events.append({'status': 'learn', 'price': zero,
                               'mother_key': chart.learned[-1],
                               'raw_minor': chart.raw[chart.learned[-1]]})
            else:
                break
        assert len(events) == 1
        check_chart(chart, reply, chart.scales)
        check_chart(chart, reply, (F(1),)*n)
        labels, beta, cover, y, value = coverage_coefficients(reply[0], reply[1], n)
        actual = scaled_basis(positive, chart.scales, reply[2])
        raw_transfer = tuple(sum(beta[i]*actual[i][j] for i in range(rank)) for j in range(n))
        negative_slots = tuple(j for j, v in enumerate(raw_transfer) if v < 0)
        assert labels[0] == 1 and negative_slots
        # Coverage allows -epsilon slack. Independently solve the exact short
        # nonnegative box as well, so the transfer failure is not explained
        # solely by that allowed relaxation. This is an audit LP, not part of
        # the new graph certificate algorithm.
        short_basis = paired(reply[0], reply[1], n)
        inequalities, rhs, columns = box_program(short_basis, n, F(0))
        point, exact_value, _ = max_lp(inequalities, rhs, columns[0])
        coefficients = tuple(point[i]-point[len(short_basis)+i]
                             for i in range(len(short_basis)))
        exact_short = tuple(sum(coefficients[i]*reply[0][i][j] for i in range(rank))
                            for j in range(n))
        exact_transfer = tuple(sum(coefficients[i]*actual[i][j] for i in range(rank))
                               for j in range(n))
        assert min(exact_short) >= 0 and exact_short[0] == exact_value == F(3, 16)
        assert tuple(j for j, v in enumerate(exact_transfer) if v < 0) == (8,)
        raw = basis_tableau(positive, reply[2])
        raw_dual, _ = dual_chart(raw, reply[2], n)
        cache = [*cache, *cache_for_table(raw, raw_dual)]
        assert cached_certificate(cache, 0, {1: negative, -1: positive}) is None
        new_certificate = certify(matrix)
        assert all(value > 0 for value in new_certificate['negative'])
        events.append({'status': 'success', 'price': zero, 'basis': reply[2],
                       'labels': labels, 'coverage_beta': beta, 'coverage_weights': cover,
                       'coverage_objective': value, 'original_positive_transfer': raw_transfer,
                       'original_negative_transfer_slots': negative_slots,
                       'exact_short_nonnegative_target_maximum': exact_value,
                       'exact_short_nonnegative_coefficients': coefficients,
                       'exact_short_nonnegative_witness': exact_short,
                       'exact_short_witness_original_transfer': exact_transfer,
                       'exact_short_witness_negative_original_slots': [8],
                       'all_tested_bases_cumulative_pair_target_exit': False,
                       'new_signed_original_exit': True})
        return {'from_empty_history_and_zero_price': True, 'events': events,
                'parameters': {'epsilon': chart.eps, 'error': chart.error,
                               'log_grid_denominator': chart.q,
                               'truncation_cutoff': chart.spec.cutoff},
                'scope': 'One actual cold exact-grid reference calibration after the listed cheap checks. Not a funded tree and not a long history. The signed certificate can already be computed before this quote.'}


def checks():
    height = 180
    arcs = near_critical_arcs(height)
    matrix = network_matrix(5, arcs)
    cold, positive, negative, cache = original_checks(matrix, basis_checks=True)
    answer = certify(matrix)
    assert not any(answer['positive']) and min(answer['negative']) > 0
    actual = actual_zero(matrix, cache)
    recovery = []
    for log_cap in (2, 8, 16, 32, 64):
        stats = Counter()
        old_certificate = witness(positive, 0, 15, log_cap, stats)
        if log_cap < 64:
            assert old_certificate is None and stats['cycle_rejections'] == 1
        else:
            assert old_certificate is not None
        recovery.append({'log_cap': log_cap, 'old_repair_exits': old_certificate is not None,
                         'counts': dict(stats)})
    subdivisions = []
    for length in (1, 2, 3, 4):
        rank, expanded = subdivide(arcs, length)
        g = network_matrix(rank, expanded)
        guards, _, _, _ = original_checks(g)
        certificate = certify(g)
        assert all(v > 0 for v in certificate['negative'])
        subdivisions.append({'subdivision_length': length, 'directed_girth': 3*length,
                             'minimum_original_negative_rows_in_any_certificate': 3*length,
                             'cold_checks': guards, 'signed_certificate': certificate})
    return {'near_critical_cold_example': {'height': height, 'arcs': arcs, 'matrix': matrix,
                                          'cold_checks': cold, 'signed_certificate': answer,
                                          'unbounded_condition_witness': condition_witness(positive, height),
                                          'actual_zero_calibration': actual,
                                          'separate_stage34_recovery_audit': recovery},
            'subdivision_family': subdivisions,
            'scope': 'A complete recognized original sign class, with explicit original certificates and polynomial height. No full-LP exponent reduction and no claim that all older recovery options fail.'}


if __name__ == '__main__':
    result = checks()
    Path(__file__).with_suffix('.json').write_text(json.dumps(result, default=str, indent=2, sort_keys=True)+'\n')
    print(json.dumps({'cold_rank': 5, 'cold_coordinates': 15,
                      'actual_zero_quote_successes': 1, 'actual_learning_events': 1,
                      'subdivision_lengths': [1, 2, 3, 4],
                      'old_repair_at_log_cap_64_exits': True,
                      'signed_original_certificates_pass': True}, indent=2))
