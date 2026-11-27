"""Check feedback-colored index faces and their forest bound on exact LP traces."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21 import full_market


def priority_gain(utilities, payoffs):
    """Each comparison is strict exactly when the other payoff wins a tie."""
    for payoff in sorted(set(payoffs)):
        for i, candidate in enumerate(payoffs):
            if candidate == payoff and all(
                utilities[i] >= utilities[j] if payoff < other else utilities[i] > utilities[j]
                for j, other in enumerate(payoffs) if other != payoff
            ):
                return payoff
    raise AssertionError("a maximal class always exists")


def colored_face(costs, payoffs, i, j):
    """Twice the separating half-integer for D_ij, or None for equal payoffs."""
    if payoffs[i] == payoffs[j]:
        return None
    return 2 * (costs[i] - costs[j]) + (1 if payoffs[i] > payoffs[j] else -1)


def supported_payoffs(costs, payoffs, cell):
    """Exact attainable gains in an integer difference-constraint cell."""
    size = len(costs)
    supported = set()
    for i, payoff in enumerate(payoffs):
        edges = list(cell)
        for j, other in enumerate(payoffs):
            if other != payoff:
                edges.append((i, j, costs[j] - costs[i] - int(other < payoff)))
        # An edge source -> target bounds x[target] - x[source] above.
        distance = [0] * size
        for _ in range(size):
            changed = False
            for source, target, limit in edges:
                candidate = distance[source] + limit
                if candidate < distance[target]:
                    distance[target] = candidate
                    changed = True
            if not changed:
                supported.add(payoff)
                break
    return supported


def crossing_bound(k, query, old_faces):
    """Weighted independent sets after contracting the query edge."""
    edges = tuple(combinations(range(k + 1), 2))
    counts = tuple(len(old_faces[e]) if e in old_faces else 0 for e in edges)
    return sum(prod_counts(counts, indices) for indices in forest_terms(k, query))


def prod_counts(counts, subset):
    result = 1
    for i in subset:
        result *= counts[i]
    return result


@lru_cache(None)
def forest_terms(k, query):
    edges = tuple(combinations(range(k + 1), 2))
    usable = [i for i, e in enumerate(edges) if e != query]
    terms = []
    for size in range(k):
        for subset in combinations(usable, size):
            parent = list(range(k + 1))

            def root(i):
                while parent[i] != i:
                    i = parent[i]
                return i

            for a, b in (query, *(edges[i] for i in subset)):
                a, b = root(a), root(b)
                if a == b:
                    break
                parent[a] = b
            else:
                terms.append(subset)
    return terms


def check_small():
    validated = 0
    for k in (1, 2, 3, 4):
        for u in product(range(-1, 2), repeat=k):
            utilities = (0,) + u
            for labels in product((-1, 1), repeat=k):
                payoffs = (0,) + labels
                actual = min(a for x, a in zip(utilities, payoffs) if x == max(utilities))
                assert priority_gain(utilities, payoffs) == actual
                # Pick nonzero offsets so both signs and the half-integer shift matter.
                costs = tuple(range(k + 1))
                points = tuple(x + c for x, c in zip(utilities, costs))
                for i, j in combinations(range(k + 1), 2):
                    face = colored_face(costs, payoffs, i, j)
                    if face is not None:
                        i_wins = (utilities[i], -payoffs[i]) > (utilities[j], -payoffs[j])
                        assert i_wins == (2 * (points[i] - points[j]) > face)
                validated += 1

    k = 3
    edges = tuple(combinations(range(k + 1), 2))
    vertices = [(0, *x) for x in product(range(-3, 4), repeat=k)]
    geometries = (
        {(0, 1): (-5, -1, 1, 3, 5)},
        {(0, 1): (-3, 3), (1, 2): (-1, 3), (0, 2): (1, 3)},
        {e: (-1, 3) for e in edges},
    )
    crossings = 0
    for prior in geometries:
        raw_faces = [(*e, t) for e, values in prior.items() for t in values]
        for query in edges:
            i, j = query
            for threshold in (-7, -3, 1, 5, 7):
                seen = defaultdict(set)
                for point in vertices:
                    bits = tuple(2 * (point[a] - point[b]) > t for a, b, t in raw_faces)
                    seen[bits].add(2 * (point[i] - point[j]) > threshold)
                cut_cells = sum(len(sides) == 2 for sides in seen.values())
                assert cut_cells <= crossing_bound(k, query, prior)
                crossings += 1
    assert crossing_bound(3, (0, 1), geometries[0]) == 1
    assert crossing_bound(3, (0, 2), geometries[0]) == 6
    support_checks = 0
    bounded = [(0, i, 2) for i in (1, 2, 3)] + [(i, 0, 2) for i in (1, 2, 3)]
    for cut in ([], [(1, 2, -1)], [(1, 2, -1), (2, 1, 0)], [(0, 1, -2), (3, 2, 0)]):
        cell = bounded + cut
        for offsets in ((0, 0, 0, 0), (0, 1, -2, 2), (0, -1, 1, -1)):
            for labels in product((-1, 1), repeat=3):
                payoffs = (0, *labels)
                observed = set()
                for x in product(range(-2, 3), repeat=3):
                    pt = (0, *x)
                    if all(pt[b] - pt[a] <= lim for a, b, lim in cell):
                        util = [v - c for v, c in zip(pt, offsets)]
                        observed.add(min(a for r, a in zip(util, payoffs) if r == max(util)))
                assert supported_payoffs(offsets, payoffs, cell) == observed
                support_checks += 1
    return validated, crossings, support_checks


class TraceTree(full_market.CheckpointTree):
    """Associate each true settlement with the block owning its wealth."""

    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.instances = []
        self.owners = []

    def run_node(self, path, funds, block_root):
        if block_root:
            self.instances.append([])
            self.owners.append(len(self.instances) - 1)
        try:
            return super().run_node(path, funds, block_root)
        finally:
            if block_root:
                self.owners.pop()


def check_trace(sign, depth, schedule, fan):
    tree = TraceTree(sign, depth, schedule, fan, 1, Fraction(1, 2**60))
    select, settle = full_market.best_price, full_market.menu_gain
    pending = []
    expert_groups_checked = 0

    def select_and_record(pool, weights, path, n):
        q, menus = select(pool, weights, path, n)
        pending.append([tree.owners[-1], tree.types[len(path)], path, q, len(menus)])
        return q, menus

    @lru_cache(None)
    def check_menu(h, menu, quote, feedback):
        utilities = (0, *(b - h * quote[i] for i, b in menu))
        payoffs = (0, *(h * feedback[i] for i, _ in menu))
        value = settle(h, menu, quote, feedback)
        assert priority_gain(utilities, payoffs) == value
        return value

    def settle_and_record(h, menu, quote, feedback):
        nonlocal expert_groups_checked
        owner, _, _, q, _ = pending[-1]
        assert owner == tree.owners[-1] and quote == q
        gain = check_menu(h, menu, quote, feedback)
        expert_groups_checked += 1
        pending[-1][-1] -= 1
        if pending[-1][-1] == 0:
            _, k, path, _, _ = pending.pop()
            tree.instances[owner].append((k, path, quote, feedback))
        return gain

    with patch.object(full_market, "best_price", select_and_record), \
         patch.object(full_market, "menu_gain", settle_and_record):
        result, counts = tree.run()
    assert not pending and counts["actual label calls"] == sum(map(len, tree.instances))
    totals = Counter()
    for instance in tree.instances:
        baseline, colored = defaultdict(set), defaultdict(set)
        for k, path, q, v in instance:
            # A future pivot has only the exit and contributes no face.
            anchors = [None, *product(range(len(path)), range(tree.n))]
            for h, slots, pivot in product((-1, 1), product(range(tree.n), repeat=k), anchors):
                ref = 0 if pivot is None else path[pivot[0]][pivot[1]]
                c = (0, *(h * (q[i] - ref) for i in slots))
                a = (0, *(h * v[i] for i in slots))
                for i, j in combinations(range(k + 1), 2):
                    key = (h, slots, pivot, i, j)
                    middle = 2 * (c[i] - c[j])
                    baseline[key].update((middle - 1, middle + 1))
                    face = colored_face(c, a, i, j)
                    if face is not None:
                        colored[key].add(face)
        totals["full_distinct_faces"] += sum(map(len, baseline.values()))
        totals["gain_distinct_faces"] += sum(map(len, colored.values()))
        assert all(faces <= baseline[key] for key, faces in colored.items())
    assert 0 < totals["gain_distinct_faces"] < totals["full_distinct_faces"]
    return dict(sign=sign, depth=depth, result=result, calls=counts["actual label calls"],
                instances=len(tree.instances), distinct_quotes=counts["distinct proposals"],
                checked_profiles=expert_groups_checked, **totals)


def check_prefix_charges():
    """Check every cut in small call trees and the two universal schedules."""
    from research.stage22.schedules import CASES, evaluate
    from math import prod

    checked_prefixes = 0
    for depths, roots, regular in (
        ((2, 1, 2), (3, 1, 3), (3, 1, 3)),
        ((1, 3, 2), (1, 3, 1), (1, 3, 1)),
    ):
        stages = len(depths)
        root_probes = [sum(r**a for a in range(d)) for r, d in zip(regular, depths)]
        boundaries = [c * r**(d - 1) for c, r, d in zip(roots, regular, depths)]
        below = [prod(boundaries[i+1:]) for i in range(stages)]

        def labels(stage, local_depth):
            for _ in range(roots[stage] if local_depth == 0 else regular[stage]):
                if local_depth + 1 < depths[stage]:
                    yield from labels(stage, local_depth + 1)
                elif stage + 1 < stages:
                    yield from labels(stage + 1, 0)
                yield stage, local_depth

        settled, bottom, probes = ([0] * stages for _ in range(3))
        for i, level in labels(0, 0):
            settled[i] += 1
            bottom[i] += level + 1 == depths[i]
            probes[i] += level == 0
            for j in range(stages):
                assert probes[j] * root_probes[j] <= settled[j]
                assert settled[j] <= depths[j] * bottom[j]
                assert bottom[j] * below[j] <= bottom[-1]
            checked_prefixes += 1

    bounds = {}
    for case in CASES[:2]:
        rows, _, quota_sum, _, _ = evaluate(case)
        charge, scans, flows = [], [], []
        for k, _, ell, width, cumulative, _, peak in rows:
            charge.append(k + 1 + (k - 1) * ell + width - (quota_sum - cumulative))
            scans.append(peak["scan"])
            flows.append(peak["flow"])
        expected = ("13.08", "13.10", "13.09", "13.08", "13.12", "13.12") if case.short else (
            "13.70", "13.69", "13.67", "13.67", "13.70")
        assert charge == list(map(Fraction, expected))
        successful = max(*charge, *scans, *flows, 13)
        assert successful == Fraction("16.24" if case.short else "13.70")
        assert max(successful, Fraction(81, 4)) == Fraction("20.25")
        bounds[case.name] = dict(index=[str(x) for x in charge], successful=str(successful),
                                 with_restart="81/4")
    return dict(tree_prefixes=checked_prefixes, certified=bounds)


def check():
    cases, crossings, support_checks = check_small()
    rows = []
    for sign in (-1, 1):
        rows.append(check_trace(sign, 3, {0: 3, 2: 3}, 3))
        rows.append(check_trace(sign, 6, dict(enumerate((5, 5, 4, 4, 3, 3))),
                                (3, 1, 1, 1, 1, 3)))
    return dict(payoff_cases=cases, crossing_cases=crossings,
                cell_support_cases=support_checks, prefix_charging=check_prefix_charges(),
                runs=rows)


if __name__ == "__main__":
    import json
    print(json.dumps(check(), ensure_ascii=False, sort_keys=True))
