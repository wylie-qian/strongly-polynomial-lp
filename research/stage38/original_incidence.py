"""Original-matrix balanced-incidence prepass, independent of greedy bases.

This recognizes a supplied matrix representation, not all graphic matroids.
Columns may have at most two original nonzeros.  A signed row gauge must
balance each two-entry column.  The resulting digraph gives exact row-space
and kernel certificates by SCCs.  No price, bit-length search, general LP,
or unreported choice of a favorable basis is used.
"""

from collections import deque
from fractions import Fraction as F
from pathlib import Path
import json
import random
import sys


def verify(matrix, answer, width=None):
    m = len(matrix)
    n = len(matrix[0]) if m else (0 if width is None else width)
    plus, minus, coeff = answer['positive'], answer['negative'], answer['row_coefficients']
    assert len(plus) == len(minus) == n and len(coeff) == m
    assert all(v >= 0 for v in plus + minus)
    for j in range(n):
        assert sum((coeff[i] * matrix[i][j] for i in range(m)), F(0)) == plus[j]
        assert plus[j] + minus[j] > 0 and plus[j] * minus[j] == 0
    for row in matrix:
        assert sum((x * z for x, z in zip(row, minus)), F(0)) == 0
    return True


def scc_by_reachability(vertices, edges):
    """Simple O(V(V+E)) graph routine; no recursion-depth assumptions."""
    adj = [[] for _ in range(vertices)]
    for j, u, v, weight in edges:
        adj[u].append((v, j))
    reach = []
    for source in range(vertices):
        seen, todo = {source}, deque([source])
        while todo:
            u = todo.popleft()
            for v, _ in adj[u]:
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
        reach.append(seen)
    component = [-1] * vertices
    count = 0
    for u in range(vertices):
        if component[u] != -1:
            continue
        for v in reach[u]:
            if u in reach[v]:
                component[v] = count
        count += 1
    dag = [set() for _ in range(count)]
    indegree = [0] * count
    for _, u, v, _ in edges:
        a, b = component[u], component[v]
        if a != b and b not in dag[a]:
            dag[a].add(b)
            indegree[b] += 1
    todo = deque(i for i in range(count) if not indegree[i])
    level = [0] * count
    visited = 0
    while todo:
        a = todo.popleft()
        visited += 1
        for b in sorted(dag[a]):
            level[b] = max(level[b], level[a] + 1)
            indegree[b] -= 1
            if not indegree[b]:
                todo.append(b)
    assert visited == count
    return component, [level[component[v]] for v in range(vertices)], adj


def original_incidence(matrix, *, width=None):
    """Return complete original certificates, or a precise nonrecognition.

    Signed row factors are permitted: row operations preserve row space.
    Singleton columns connect to an added anchor row; that row is minus
    the sum of the scaled original rows, so it does not enlarge row space.
    """
    a = tuple(tuple(map(F, row)) for row in matrix)
    m = len(a)
    n = len(a[0]) if m else (0 if width is None else width)
    assert n >= 0 and all(len(row) == n for row in a)
    if width is not None:
        assert width == n
    support = [[i for i in range(m) if a[i][j] != 0] for j in range(n)]
    if any(len(s) > 2 for s in support):
        return {'status': 'not_applicable', 'reason': 'original_column_has_three_nonzeros'}
    adjacency = [[] for _ in range(m)]
    for j, s in enumerate(support):
        if len(s) == 2:
            u, v = s
            adjacency[u].append((v, -a[u][j] / a[v][j]))
            adjacency[v].append((u, -a[v][j] / a[u][j]))
    gauge = [None] * m
    for root in range(m):
        if gauge[root] is not None:
            continue
        gauge[root] = F(1)
        todo = deque([root])
        while todo:
            u = todo.popleft()
            for v, ratio in adjacency[u]:
                candidate = gauge[u] * ratio
                if gauge[v] is None:
                    gauge[v] = candidate
                    todo.append(v)
                elif gauge[v] != candidate:
                    return {'status': 'not_applicable', 'reason': 'unbalanced_gain_cycle'}
    assert all(r is not None and r != 0 for r in gauge)
    anchor = m
    edges, zeros = [], []
    for j, s in enumerate(support):
        if not s:
            zeros.append(j)
            continue
        u = s[0]
        q = gauge[u] * a[u][j]
        if len(s) == 1:
            v = anchor
        else:
            v = s[1]
            assert gauge[v] * a[v][j] == -q
        if q > 0:
            edges.append((j, v, u, q))
        else:
            edges.append((j, u, v, -q))
    component, potential, adj = scc_by_reachability(m + 1, edges)
    coeff = tuple(gauge[i] * (potential[i] - potential[anchor]) for i in range(m))
    plus = tuple(sum((coeff[i] * a[i][j] for i in range(m)), F(0)) for j in range(n))
    counts = [0] * n
    lengths = []
    for j, tail, head, weight in edges:
        if component[tail] != component[head]:
            assert plus[j] > 0
            continue
        assert plus[j] == 0
        # Close this edge with a simple path from its head to its tail.
        parent, todo = {head: None}, deque([head])
        while todo and tail not in parent:
            u = todo.popleft()
            for v, e in adj[u]:
                if component[v] == component[head] and v not in parent:
                    parent[v] = (u, e)
                    todo.append(v)
        assert tail in parent
        counts[j] += 1
        v, length = tail, 1
        while v != head:
            u, e = parent[v]
            counts[e] += 1
            length += 1
            v = u
        assert length <= m + 1
        lengths.append(length)
    minus = [F(0)] * n
    for j in zeros:
        minus[j] = F(1)
    for j, tail, head, weight in edges:
        minus[j] = F(counts[j]) / weight
    result = {'status': 'certificate', 'positive': plus, 'negative': tuple(minus),
              'row_coefficients': coeff, 'row_gauge': tuple(gauge),
              'components': tuple(component), 'potential': tuple(potential),
              'original_columns': n, 'original_rows': m, 'edges': tuple(edges),
              'cycle_counts': tuple(counts), 'cycle_lengths': tuple(lengths)}
    verify(a, result, width=n)
    return result


def prepass_then(matrix, fallback, *, state=None, width=None):
    """Install before the existing greedy dispatcher without resetting state.

    `fallback(matrix, state, width)` receives the identical original objects.
    It can call Stage37 dispatch with the caller's existing general fallback.
    Successful results additionally carry the unchanged caller state.
    """
    answer = original_incidence(matrix, width=width)
    if answer['status'] != 'certificate':
        return fallback(matrix, state, width)
    answer['state'] = state
    return answer


def greedy_graph(matrix):
    """The Stage37 dispatcher's fixed first-row/left-to-right pivot rule."""
    work = [list(map(F, row)) for row in matrix]
    m, n = len(work), len(work[0])
    pivots = []
    for j in range(n):
        r = len(pivots)
        if r == m:
            break
        p = next((i for i in range(r, m) if work[i][j] != 0), None)
        if p is None:
            continue
        work[r], work[p] = work[p], work[r]
        d = work[r][j]
        work[r] = [x / d for x in work[r]]
        for i in range(m):
            if i != r:
                d = work[i][j]
                work[i] = [x - d * y for x, y in zip(work[i], work[r])]
        pivots.append(j)
    other = [j for j in range(n) if j not in pivots]
    g = tuple(tuple(work[i][j] for j in other) for i in range(len(pivots)))
    signed = all(sum(g[i][j] > 0 for i in range(len(g))) <= 1 and
                 sum(g[i][j] < 0 for i in range(len(g))) <= 1
                 for j in range(len(other)))
    return tuple(pivots), g, signed


def make_matrix(vertices, arcs, row_scale=None, weights=None):
    row_scale = [F(1)] * vertices if row_scale is None else row_scale
    weights = [F(1)] * len(arcs) if weights is None else weights
    a = [[F(0)] * len(arcs) for _ in range(vertices)]
    for j, ((u, v), weight) in enumerate(zip(arcs, weights)):
        if u is not None:
            a[u][j] -= weight / row_scale[u]
        if v is not None:
            a[v][j] += weight / row_scale[v]
    return tuple(map(tuple, a))


def checks():
    arcs = [(0, 1), (2, 1), (2, 3), (4, 3), (0, 4),
            (1, 2), (3, 0), (3, 4), (4, 2)]
    raw = make_matrix(5, arcs)
    p, g, recognized = greedy_graph(raw)
    assert not recognized
    assert any(sum(row[j] > 0 for row in g) >= 2 and
               sum(row[j] < 0 for row in g) >= 2 for j in range(len(g[0])))
    result = original_incidence(raw)
    assert result['status'] == 'certificate' and all(x > 0 for x in result['negative'])
    # Also invoke the actual pinned old dispatcher when its unchanged source
    # has been restored.  The local greedy_graph above is checked against it.
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
    try:
        from research.stage37.dispatch import dispatch as old_dispatch
    except ModuleNotFoundError:
        old_dispatch_check = {'executed': False, 'reason': 'old source not restored'}
    else:
        calls, marker, state = [], object(), {'history': ('already-observed',)}

        def fallback(table, received_state):
            assert received_state is state
            calls.append(table)
            return marker

        assert old_dispatch(raw, fallback, state=state) is marker and len(calls) == 1
        assert calls[0].pivots == p and calls[0].graph == g
        old_dispatch_check = {'executed': True, 'fallback_calls': 1,
                              'state_identity_preserved': True}
    # Signed row gauges preserve row space; positive column weights preserve
    # side/support semantics. Verify the actual transformed input independently.
    transformed = make_matrix(5, arcs,
        [F(2**180), F(-3, 2**120), F(7), F(-1, 5), F(2**90)],
        [F(2**(20*j), j+1) for j in range(len(arcs))])
    transformed_result = original_incidence(transformed)
    assert transformed_result['status'] == 'certificate'
    assert all(x > 0 for x in transformed_result['negative'])
    concrete = {'original_matrix': raw, 'greedy_pivots': p, 'greedy_graph': g,
                'old_signed_graph_condition': recognized, 'new_certificate': result,
                'scope': 'old fixed sign gate fails; no claim that every older certificate heuristic fails'}
    rng = random.Random(20261201038)
    completed, mixed, old_rejected = 0, 0, 0
    for _ in range(160):
        vertices = rng.randint(1, 8)
        arcs = []
        for _ in range(rng.randint(0, 20)):
            u, v = rng.randrange(vertices+1), rng.randrange(vertices+1)
            if u == v:
                arcs.append((None, None))
            else:
                arcs.append((None if u == vertices else u, None if v == vertices else v))
        row_scale = [F(rng.choice((-1, 1)) * rng.randint(1, 11), rng.randint(1, 9))
                     for _ in range(vertices)]
        weights = [F(rng.randint(1, 13), rng.randint(1, 11)) for _ in arcs]
        a = make_matrix(vertices, arcs, row_scale, weights)
        answer = original_incidence(a, width=len(arcs))
        assert answer['status'] == 'certificate'
        completed += 1
        mixed += int(any(answer['positive']) and any(answer['negative']))
        if arcs:
            old_rejected += int(not greedy_graph(a)[2])
    # The rejection must be real: a gain-inconsistent two-entry cycle.
    unbalanced = ((F(1), F(-2)), (F(-1), F(1)))
    rejection = original_incidence(unbalanced)
    assert rejection == {'status': 'not_applicable', 'reason': 'unbalanced_gain_cycle'}
    dense_rejection = original_incidence(((1,), (1,), (-1,)))
    assert dense_rejection['reason'] == 'original_column_has_three_nonzeros'
    state, marker, calls = {'existing_history': [3, 1, 4]}, object(), []

    def guard_fallback(matrix, received_state, width):
        assert matrix is unbalanced and received_state is state and width == 2
        calls.append(matrix)
        return marker

    assert prepass_then(unbalanced, guard_fallback, state=state, width=2) is marker
    assert len(calls) == 1 and state == {'existing_history': [3, 1, 4]}
    success = prepass_then(raw, guard_fallback, state=state)
    assert success['state'] is state and len(calls) == 1
    # Exact local obstruction for x1+x2 >= x3+x4, with two positive and two
    # negative coefficients. These are one facet point and three tangent pairs.
    facet_points = [(1, 1, 1, 1), (2, 0, 1, 1), (0, 2, 1, 1),
                    (1, 1, 2, 0), (1, 1, 0, 2), (2, 1, 2, 1), (0, 1, 0, 1)]
    facet_checked = 0
    for a in range(-4, 5):
        for b in range(-4, 5):
            for c in range(-4, 5):
                for d in range(-4, 5):
                    if sum(t != 0 for t in (a, b, c, d)) > 2:
                        continue
                    rhs = a + b + c + d
                    if all(a*x+b*y+c*z+d*t <= rhs for x, y, z, t in facet_points):
                        assert a == b == c == d == rhs == 0
                    facet_checked += 1
    return {'random_certificate_cases': completed, 'random_mixed_side_cases': mixed,
            'random_old_greedy_sign_gate_rejections': old_rejected,
            'concrete_gate_failure': concrete, 'extreme_signed_row_scale_case': transformed_result,
            'actual_old_dispatch_check': old_dispatch_check,
            'rejection_checks': [rejection, dense_rejection],
            'prepass_wrapper': {'successful_case_fallback_calls': 0,
                                'rejected_case_fallback_calls': 1,
                                'input_and_state_identity_preserved': True},
            'sparse_facet_inequality_checks': facet_checked,
            'exact_arithmetic': 'fractions.Fraction',
            'not_claimed': ['arbitrary graphic representation recognition',
                            'general multihead-column solver',
                            'improved universal LP exponent', 'all old heuristics fail']}


if __name__ == '__main__':
    report = checks()
    Path(__file__).with_suffix('.json').write_text(json.dumps(report, default=str, indent=2)+'\n')
    print(json.dumps({k: v for k, v in report.items()
                      if k not in ('concrete_gate_failure', 'extreme_signed_row_scale_case')}, indent=2))
