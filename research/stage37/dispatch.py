"""One deterministic original-matrix prepass, then an explicit fallback.

The dispatcher attempts only the ordinary left-to-right greedy column basis.
It preserves the caller's state object and the fallback's return object. The
exact Fraction backend is a reference implementation of original-scalar
arithmetic, not a unit-cost implementation of general rational bit work.
"""

from dataclasses import dataclass
from fractions import Fraction as F
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage37.signed import certify, network_matrix


def dot(a, b):
    return sum((x*y for x, y in zip(a, b, strict=True)), F(0))


@dataclass(frozen=True)
class GreedyTable:
    original: tuple
    width: int
    reduced_rows: tuple
    row_transform: tuple
    pivots: tuple
    permutation: tuple
    basic_rows: tuple
    graph: tuple
    row_eliminations: int

    @property
    def rank(self):
        return len(self.pivots)


@dataclass(frozen=True)
class OriginalCertificate:
    positive: tuple
    negative: tuple
    original_row_coefficients: tuple
    prepared: GreedyTable
    state: object
    route: str


def verify_table(table):
    """Check both row-space inclusions from the ORIGINAL input matrix."""
    a, n = table.original, table.width
    m, r = len(a), table.rank
    assert len(table.reduced_rows) == len(table.row_transform) == m
    assert all(len(row) == n for row in a+table.reduced_rows)
    assert all(len(row) == m for row in table.row_transform)
    assert len(table.permutation) == n and sorted(table.permutation) == list(range(n))
    assert table.permutation[:r] == table.pivots
    assert len(table.basic_rows) == len(table.graph) == r
    for i in range(m):
        for j in range(n):
            value = sum(table.row_transform[i][k]*a[k][j] for k in range(m))
            assert table.reduced_rows[i][j] == value
        if i >= r:
            assert not any(table.reduced_rows[i])
    for i in range(r):
        assert all(table.reduced_rows[i][j] == F(i == k)
                   for k, j in enumerate(table.pivots))
        assert table.basic_rows[i] == tuple(table.reduced_rows[i][j]
                                            for j in table.permutation)
        assert table.graph[i] == table.basic_rows[i][r:]
    # This reverse inclusion proves that dependent original rows were not
    # dropped incorrectly; it does not assume that the recorded U is invertible.
    for original_row in a:
        for j in range(n):
            value = sum(original_row[p]*table.reduced_rows[k][j]
                        for k, p in enumerate(table.pivots))
            assert value == original_row[j]
    return True


def greedy_table(matrix, *, width=None):
    """Gauss-Jordan with the first nonzero row, scanning columns from zero.

    An empty matrix requires an explicit width to represent 0-by-N with N>0.
    A genuinely empty 0-by-0 input is accepted when width is omitted.
    """
    original = tuple(tuple(map(F, row)) for row in matrix)
    n = len(original[0]) if original else (0 if width is None else width)
    if width is not None:
        assert width == n
    assert isinstance(n, int) and n >= 0 and all(len(row) == n for row in original)
    m = len(original)
    work = [list(row) for row in original]
    transform = [[F(i == j) for j in range(m)] for i in range(m)]
    pivots, eliminations = [], 0
    for column in range(n):
        rank = len(pivots)
        if rank == m:
            break
        pivot = next((i for i in range(rank, m) if work[i][column] != 0), None)
        if pivot is None:
            continue
        work[rank], work[pivot] = work[pivot], work[rank]
        transform[rank], transform[pivot] = transform[pivot], transform[rank]
        divisor = work[rank][column]
        work[rank] = [value/divisor for value in work[rank]]
        transform[rank] = [value/divisor for value in transform[rank]]
        for i in range(m):
            if i == rank or work[i][column] == 0:
                continue
            factor = work[i][column]
            work[i] = [value-factor*entry for value, entry in zip(work[i], work[rank], strict=True)]
            transform[i] = [value-factor*entry for value, entry in zip(transform[i], transform[rank], strict=True)]
            eliminations += 1
        pivots.append(column)
    pivots = tuple(pivots)
    pivot_set = set(pivots)  # Short coordinate indices, never wide original scalars.
    permutation = (*pivots, *(j for j in range(n) if j not in pivot_set))
    reduced = tuple(map(tuple, work))
    basic = tuple(tuple(reduced[i][j] for j in permutation) for i in range(len(pivots)))
    graph = tuple(row[len(pivots):] for row in basic)
    result = GreedyTable(original, n, reduced, tuple(map(tuple, transform)),
                         pivots, permutation, basic, graph, eliminations)
    verify_table(result)
    return result


def verify_certificate(certificate):
    """Row membership, kernel membership, nonnegativity and full coverage."""
    a, n = certificate.prepared.original, certificate.prepared.width
    plus, minus = certificate.positive, certificate.negative
    coefficients = certificate.original_row_coefficients
    assert len(plus) == len(minus) == n and len(coefficients) == len(a)
    assert all(value >= 0 for value in (*plus, *minus))
    for j in range(n):
        assert sum(coefficients[i]*a[i][j] for i in range(len(a))) == plus[j]
    assert all(dot(row, minus) == 0 for row in a)
    assert all(p*q == 0 and p+q > 0 for p, q in zip(plus, minus, strict=True))
    return True


def dispatch(matrix, fallback, *, state=None, width=None):
    """Return OriginalCertificate, or exactly fallback(prepared, state).

    No state copying, mutation, reset, or retry occurs. A failed sign-pattern
    test calls the supplied fallback exactly once, with the new greedy basis
    available for reuse. Certificate/verification errors are not hidden as a
    fallback. The callback determines the general solver's final result type.
    """
    table = greedy_table(matrix, width=width)
    n, r = table.width, table.rank
    if r == 0:
        beta = ()
        normalized_plus, normalized_minus = (F(0),)*n, (F(1),)*n
        route = 'rank_zero'
    elif r == n:
        beta = (F(1),)*r
        normalized_plus, normalized_minus = (F(1),)*n, (F(0),)*n
        route = 'full_rank'
    else:
        signed = certify(table.graph)
        if signed is None:
            return fallback(table, state)
        beta = signed['positive_coefficients']
        normalized_plus, normalized_minus = signed['positive'], signed['negative']
        route = 'signed_gain'
    plus, minus = [F(0)]*n, [F(0)]*n
    for i, original_column in enumerate(table.permutation):
        plus[original_column] = normalized_plus[i]
        minus[original_column] = normalized_minus[i]
    coefficients = tuple(sum(beta[i]*table.row_transform[i][j] for i in range(r))
                         for j in range(len(table.original)))
    result = OriginalCertificate(tuple(plus), tuple(minus), coefficients, table, state, route)
    verify_certificate(result)
    return result


def table_from_graph(graph):
    r = len(graph)
    return tuple(tuple(F(i == j) for j in range(r))+tuple(row)
                 for i, row in enumerate(graph))


def dense_rows(matrix, row_count):
    """A known full-column-rank Vandermonde mixing, also adding dependent rows."""
    rank, n = len(matrix), len(matrix[0])
    mixing = tuple(tuple(F((i+1)**j) for j in range(rank)) for i in range(row_count))
    return tuple(tuple(sum(mixing[i][k]*matrix[k][j] for k in range(rank))
                       for j in range(n)) for i in range(row_count))


def reorder(matrix, permutation):
    assert sorted(permutation) == list(range(len(matrix[0])))
    return tuple(tuple(row[j] for j in permutation) for row in matrix)


def checks():
    from research.stage37.signed_fixtures import near_critical_arcs, subdivide

    def forbidden(table, state):
        raise AssertionError('this recognized test must not invoke fallback')

    state = {'history': [('existing_quote', (0, 0))],
             'learned': [('original_minor', 7)], 'cash': [F(3, 2), F(5, 7)]}
    state_history, state_learned, state_cash = state['history'], state['learned'], state['cash']
    records, concrete = [], None
    for height, length in ((40, 1), (180, 1), (512, 1), (180, 2), (180, 3), (180, 4)):
        rank, arcs = subdivide(near_critical_arcs(height), length)
        original = table_from_graph(network_matrix(rank, arcs))
        answer = dispatch(original, forbidden, state=state)
        assert answer.state is state and answer.prepared.rank == rank
        assert all(value > 0 for value in answer.negative) and not any(answer.positive)
        records.append({'case': 'near_critical', 'height': height, 'subdivision': length,
                        'rows': len(original), 'columns': len(original[0]),
                        'rank': answer.prepared.rank, 'route': answer.route,
                        'fallback_calls': 0, 'state_identity_preserved': True})
        if (height, length) == (180, 1):
            concrete = {'original_matrix': original, 'positive': answer.positive,
                        'negative': answer.negative,
                        'original_row_coefficients': answer.original_row_coefficients,
                        'row_transform': answer.prepared.row_transform,
                        'pivots': answer.prepared.pivots, 'permutation': answer.prepared.permutation}

    base = table_from_graph(network_matrix(5, near_critical_arcs(180)))
    # The third column is a dependent tail before later head columns. This
    # exercises a genuinely nonidentity internal coordinate permutation.
    permutation = (0, 1, 5, 2, 6, 3, 7, 4, 8, 9, 10, 11, 12, 13, 14)
    for name, matrix, back_permutation in (
        ('dense_invertible_rows', dense_rows(base, 5), tuple(range(15))),
        ('dense_dependent_rows', dense_rows(base, 7), tuple(range(15))),
        ('column_permutation', reorder(base, permutation), permutation),
        ('dense_rows_and_column_permutation', dense_rows(reorder(base, permutation), 7), permutation),
    ):
        answer = dispatch(matrix, forbidden, state=state)
        assert answer.state is state and answer.prepared.rank == 5
        backward = [F(0)]*15
        for j, original_column in enumerate(back_permutation):
            backward[original_column] = answer.negative[j]
        assert min(backward) > 0 and all(dot(row, backward) == 0 for row in base)
        if back_permutation == permutation:
            assert answer.prepared.pivots == (0, 1, 3, 5, 7)
            assert answer.prepared.permutation != tuple(range(15))
        records.append({'case': name, 'rows': len(matrix), 'columns': 15, 'rank': 5,
                        'pivots': answer.prepared.pivots, 'permutation': answer.prepared.permutation,
                        'fallback_calls': 0, 'state_identity_preserved': True,
                        'back_to_unpermuted_original_kernel': True})

    balanced = table_from_graph(network_matrix(4, [(i, (i+1) % 4, F(1), F(1)) for i in range(4)]))
    balanced_permutation = (0, 1, 4, 2, 5, 3, 6, 7)
    mixed = dense_rows(reorder(balanced, balanced_permutation), 6)
    answer = dispatch(mixed, forbidden, state=state)
    assert any(answer.positive) and any(answer.negative)
    assert answer.prepared.pivots == (0, 1, 3, 5)
    records.append({'case': 'both_nonzero_sides_after_dense_and_column_transform',
                    'rows': 6, 'columns': 8, 'rank': 4,
                    'positive': answer.positive, 'negative': answer.negative,
                    'original_row_coefficients': answer.original_row_coefficients,
                    'pivots': answer.prepared.pivots, 'fallback_calls': 0})

    boundary = (
        ('no_rows', (), 5, 'rank_zero'),
        ('zero_rows', ((0, 0, 0, 0), (0, 0, 0, 0)), 4, 'rank_zero'),
        ('full_rank', ((1, 2, 3), (0, 1, 4), (5, 6, 0)), 3, 'full_rank'),
        ('empty_zero_by_zero', (), 0, 'rank_zero'),
    )
    for name, matrix, width, expected in boundary:
        answer = dispatch(matrix, forbidden, state=state, width=width)
        assert answer.route == expected and answer.state is state
        records.append({'case': name, 'rows': len(matrix), 'columns': width,
                        'rank': answer.prepared.rank, 'route': answer.route, 'fallback_calls': 0})

    fallback_records = []
    rejection_matrices = (
        ('genuine_nonsigned_graph', ((1, 0, 1, 1), (0, 1, 1, -1))),
        # Recognition is basis dependent: do not silently search for the
        # admissible head basis after this different greedy basis is chosen.
        ('tail_first_permutation_changes_greedy_basis', reorder(base, (*range(5, 15), *range(5)))),
    )
    for name, matrix in rejection_matrices:
        calls, sentinel = [], object()

        def fallback(prepared, old_state):
            assert old_state is state
            assert old_state['history'] is state_history
            assert old_state['learned'] is state_learned
            assert old_state['cash'] is state_cash
            assert verify_table(prepared)
            calls.append(prepared)
            return sentinel

        returned = dispatch(matrix, fallback, state=state)
        assert returned is sentinel and len(calls) == 1
        fallback_records.append({'case': name, 'calls': 1,
                                 'pivots': calls[0].pivots,
                                 'prepared_original_preserved': calls[0].original == tuple(map(tuple, matrix)),
                                 'state_identity_preserved': True,
                                 'fallback_return_identity_preserved': True})
    assert state['history'] is state_history and state['learned'] is state_learned and state['cash'] is state_cash
    assert state == {'history': [('existing_quote', (0, 0))],
                     'learned': [('original_minor', 7)], 'cash': [F(3, 2), F(5, 7)]}
    return {'recognized_and_boundary_cases': records, 'fallback_cases': fallback_records,
            'concrete_original_certificate': concrete,
            'scope': 'One deterministic greedy-basis original-scalar prepass. It saves search on recognized inputs, passes state and preprocessing to one explicit fallback on all others, and does not improve the general worst-case exponent.'}


if __name__ == '__main__':
    results = checks()
    Path(__file__).with_suffix('.json').write_text(json.dumps(results, default=str, indent=2, sort_keys=True)+'\n')
    print(json.dumps({'certificate_cases': len(results['recognized_and_boundary_cases']),
                      'fallback_cases': len(results['fallback_cases']),
                      'each_fallback_called_exactly_once': True,
                      'all_original_certificates_verified': True,
                      'existing_state_preserved': True}, indent=2))
