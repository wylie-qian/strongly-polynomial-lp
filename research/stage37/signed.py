"""Complete original certificates for an available signed two-sparse tableau.

Every nonbasic column has at most one positive and one negative entry.
The old Stage17 gain graph already gives the positive inner witness. This
module additionally returns explicit original negative certificates for
every missing coordinate, using real gain cycles and balanced cycles.
There is no logarithm oracle and no original LP solve inside the routine.
"""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))


@dataclass(frozen=True)
class Edge:
    source: int
    target: int
    positive: F
    negative: F
    column: int

    @property
    def gain(self):
        return self.negative/self.positive


def parse(matrix):
    r = len(matrix)
    m = len(matrix[0]) if r else 0
    assert r > 0 and all(len(row) == m for row in matrix)
    edges, columns = [], []
    for j in range(m):
        positive = [i for i in range(r) if matrix[i][j] > 0]
        negative = [i for i in range(r) if matrix[i][j] < 0]
        if len(positive) > 1 or len(negative) > 1:
            return None
        columns.append((positive[0] if positive else None,
                        negative[0] if negative else None))
        if positive and negative:
            i, k = positive[0], negative[0]
            edges.append(Edge(k, i, matrix[i][j], -matrix[k][j], j))
    return edges, columns


def bounded_paths(r, edges, counts):
    """Synchronous at-most-r-edge DP; predecessor storage has O(r^3) indices.

    The bound on actual path length is deliberate. A Floyd implementation
    run through an amplifying cycle need not preserve this height argument.
    """
    values = [[F(i == j) for j in range(r)] for i in range(r)]
    choices = []
    for _ in range(r):
        fresh = [row.copy() for row in values]
        choice = [[None]*r for _ in range(r)]
        for s in range(r):
            for index, edge in enumerate(edges):
                candidate = values[s][edge.source]*edge.gain
                counts['path_multiplications'] += 1
                counts['path_comparisons'] += 1
                if candidate > fresh[s][edge.target]:
                    fresh[s][edge.target] = candidate
                    choice[s][edge.target] = index
        values = fresh
        choices.append(choice)

    def path(source, target):
        assert values[source][target] > 0
        result = []
        vertex = target
        for level in range(r-1, -1, -1):
            edge_index = choices[level][source][vertex]
            if edge_index is not None:
                result.append(edge_index)
                vertex = edges[edge_index].source
        assert vertex == source and len(result) <= r
        result.reverse()
        value, vertex = F(1), source
        for index in result:
            edge = edges[index]
            assert edge.source == vertex
            value *= edge.gain
            vertex = edge.target
        assert vertex == target and value == values[source][target]
        return result

    return values, path


def matrix_image(matrix, z):
    return tuple(sum(row[j]*z[j] for j in range(len(z))) for row in matrix)


def certify(matrix):
    """Return full complementary original witnesses, or a pattern rejection."""
    matrix = tuple(tuple(map(F, row)) for row in matrix)
    parsed = parse(matrix)
    if parsed is None:
        return None
    edges, columns = parsed
    r, m = len(matrix), len(matrix[0])
    counts = Counter()
    paths, get_path = bounded_paths(r, edges, counts)
    negative_sources = {k: j for j, (i, k) in enumerate(columns)
                        if i is None and k is not None}
    gain_sources = {i for i in range(r) if paths[i][i] > 1}
    bad = set(negative_sources) | gain_sources
    inactive = {s for s in range(r) if any(paths[s][b] > 0 for b in bad)}
    active = set(range(r))-inactive
    beta = tuple(sum(paths[s][i] for s in active) if i in active else F(0)
                 for i in range(r))
    slack = tuple(sum(beta[i]*matrix[i][j] for i in range(r)) for j in range(m))
    positive = (*beta, *slack)
    assert min(positive, default=0) >= 0
    assert {i for i, v in enumerate(beta) if v} == active

    def cycle_flow(walk, source):
        z, amount = [F(0)]*m, F(1)
        vertex = source
        for index in reversed(walk):
            edge = edges[index]
            assert edge.target == vertex
            z[edge.column] += amount/edge.positive
            amount *= edge.gain
            vertex = edge.source
        assert vertex == source
        image = matrix_image(matrix, z)
        assert all(-image[i] == (amount-1 if i == source else 0) for i in range(r))
        assert min(z, default=0) >= 0
        return z, amount

    base_flows = {}
    cycle_records = []
    for b in sorted(bad):
        if b in negative_sources:
            j = negative_sources[b]
            z = [F(0)]*m
            z[j] = -1/matrix[b][j]
        else:
            walk = get_path(b, b)
            z, gain = cycle_flow(walk, b)
            assert gain > 1
            z = [v/(gain-1) for v in z]
            cycle_records.append({'source': b, 'columns': [edges[e].column for e in walk],
                                  'gain': gain})
        assert tuple(-v for v in matrix_image(matrix, z)) == tuple(F(i == b) for i in range(r))
        base_flows[b] = z

    head_flows = {}
    for s in sorted(inactive):
        b = next(b for b in sorted(bad) if paths[s][b] > 0)
        z, amount, vertex = list(base_flows[b]), F(1), b
        walk = get_path(s, b)
        for index in reversed(walk):
            edge = edges[index]
            assert edge.target == vertex
            z[edge.column] += amount/edge.positive
            amount *= edge.gain
            vertex = edge.source
        assert vertex == s and amount > 0
        z = [v/amount for v in z]
        assert tuple(-v for v in matrix_image(matrix, z)) == tuple(F(i == s) for i in range(r))
        head_flows[s] = z

    all_flows = list(head_flows.values())
    balanced_records = []
    edge_by_column = {edge.column: index for index, edge in enumerate(edges)}
    for j, value in enumerate(slack):
        if value > 0:
            continue
        i, k = columns[j]
        if i is None:
            z = [F(0)]*m
            z[j] = 1
        elif i in inactive:
            z = list(head_flows[i])
            z[j] += 1/matrix[i][j]
        else:
            assert k in active and i in active
            # Every source-potential difference is nonnegative. Their sum
            # vanishes, so the source i itself closes this edge at unit gain.
            index = edge_by_column[j]
            edge = edges[index]
            assert paths[i][i] == 1 and paths[i][k]*edge.gain == 1
            walk = [*get_path(i, k), index]
            z, gain = cycle_flow(walk, i)
            assert gain == 1
            balanced_records.append({'column': j, 'columns': [edges[e].column for e in walk],
                                     'gain': gain})
        assert z[j] > 0 and min(z, default=0) >= 0
        assert max(matrix_image(matrix, z), default=0) <= 0
        all_flows.append(z)

    z = tuple(sum(flow[j] for flow in all_flows) for j in range(m))
    negative = (*(-v for v in matrix_image(matrix, z)), *z)
    # A fully independent certificate check: both vectors lie in the original
    # paired spaces, are nonnegative, and cover every coordinate exclusively.
    assert min(negative, default=0) >= 0
    assert all(a*b == 0 and a+b > 0 for a, b in zip(positive, negative, strict=True))
    assert sum(a*b for a, b in zip(positive, negative, strict=True)) == 0
    counts['head_certificates'] = len(head_flows)
    counts['zero_tail_certificates'] = len(all_flows)-len(head_flows)
    return {'positive': positive, 'negative': negative, 'positive_coefficients': beta,
            'negative_coefficients': z, 'active_heads': sorted(active),
            'gain_cycles': cycle_records, 'balanced_cycles': balanced_records,
            'counts': dict(counts)}


def network_matrix(rank, arcs):
    matrix = [[F(0)]*len(arcs) for _ in range(rank)]
    for j, (source, target, a, b) in enumerate(arcs):
        if target is not None:
            matrix[target][j] = F(a)
        if source is not None:
            matrix[source][j] = -F(b)
    return matrix


def random_checks():
    rng = Random(3701)
    counts = Counter()
    for r in range(1, 8):
        for _ in range(70):
            arcs = []
            for _ in range(r+3):
                ends = rng.sample(range(r+2), 2)
                source = ends[0] if ends[0] < r else None
                target = ends[1] if ends[1] < r else None
                a, b = (F(rng.randint(1, 7), rng.randint(1, 5)) for _ in range(2))
                arcs.append((source, target, a, b))
            matrix = network_matrix(r, arcs)
            result = certify(matrix)
            assert result is not None
            counts['original_strict_complementarity_checks'] += 1
            counts['nonzero_positive_sides'] += any(result['positive'])
            counts['nonzero_negative_sides'] += any(result['negative'])
            counts['gain_cycles'] += len(result['gain_cycles'])
            counts['balanced_cycles'] += len(result['balanced_cycles'])
    # Condition recognition is not silently replaced by an LP solver.
    assert certify(((1, 1), (1, -1))) is None
    return dict(counts)


if __name__ == '__main__':
    result = {'random_checks': random_checks()}
    Path(__file__).with_suffix('.json').write_text(json.dumps(result, default=str, indent=2)+'\n')
    print(json.dumps(result, indent=2))
