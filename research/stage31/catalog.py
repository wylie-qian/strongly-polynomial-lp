"""Exact basis exchange, circuit certificates, and determinant marginal checks."""

from bisect import bisect_left, bisect_right
from collections import Counter, deque
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage15.check_cactus import basis_tableau, determinant, independent_rows
from research.stage17.check_matrix_progress import cocircuit, dual_chart
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import median, menu_gain
from research.stage25.calibration import exact_labels
from research.stage26.basis import newton_chart


@dataclass(frozen=True)
class BasisVisit:
    basis: tuple
    chart: list


@dataclass(frozen=True)
class Feasibility:
    side: int
    witness: tuple
    certificate: tuple
    visits: int
    component_size: int


def slots(table, columns):
    return [[row[i] for i in columns] for row in table]


def dot(left, right):
    return sum(a * b for a, b in zip(left, right, strict=True))


def mother(matrix, rhs, dimension):
    """Row basis for the slack space of Ax <= b, with the anchor last."""
    rows = [[*(-row[j] for row in matrix), 0] for j in range(dimension)]
    rows.append([*rhs, 1])
    return [rows[i] for i in independent_rows(rows)]


def anchor_component(table, size, target):
    basis = tuple(independent_rows(list(zip(*table))))
    graph = [set() for _ in range(size)]
    chart = newton_chart(table, basis) if basis else []
    for i, row in zip(basis, chart, strict=True):
        for j, coefficient in enumerate(row):
            if j != i and coefficient:
                graph[i].add(j)
                graph[j].add(i)
    component = {target}
    todo = [target]
    while todo:
        j = todo.pop()
        new = graph[j] - component
        component.update(new)
        todo.extend(new)
    component = tuple(sorted(component))
    local = slots([row for i, row in zip(basis, chart, strict=True) if i in component],
                  component)
    local_basis = tuple(component.index(i) for i in basis if i in component)
    return component, local, local_basis


def basis_visits(table, size, home, limit):
    """Visit no more than `limit` bases and never insert more than `limit` keys."""
    if limit < 1:
        return
    visited = {home}
    queue = deque([home])
    while queue:
        basis = queue.popleft()
        chart = newton_chart(table, basis) if basis else []
        yield BasisVisit(basis, chart)
        if len(visited) == limit:
            continue
        rest = [i for i in range(size) if i not in basis]
        for removed, row in zip(basis, chart, strict=True):
            for inserted in rest:
                if not row[inserted]:
                    continue
                move = tuple(sorted((*[i for i in basis if i != removed], inserted)))
                if move in visited:
                    continue
                visited.add(move)
                queue.append(move)
                if len(visited) == limit:
                    break
            if len(visited) == limit:
                break


def normalized_target(row, target):
    if not row[target]:
        return None
    ray = tuple(F(x) / row[target] for x in row)
    return ray if all(x >= 0 for x in ray) else None


def find_circuit(table, size, target, limit):
    component, local, basis = anchor_component(table, size, target)
    local_target = component.index(target)
    for visit_count, visit in enumerate(basis_visits(local, len(component), basis, limit), 1):
        opposite, _ = dual_chart(visit.chart, visit.basis, len(component))
        for side, rows in ((1, visit.chart), (-1, opposite)):
            for row in rows:
                ray = normalized_target(row, local_target)
                if ray is not None:
                    result = [F(0)] * size
                    for i, value in zip(component, ray, strict=True):
                        result[i] = value
                    return side, tuple(result), visit_count, len(component)
    return None


def feasible_point(matrix, rhs, dimension, slacks):
    values = [F(0)] * dimension
    cols = independent_rows(list(zip(*matrix)))
    raw = [[*[row[j] for j in cols], b - s]
           for row, b, s in zip(matrix, rhs, slacks, strict=True)]
    rows = independent_rows([row[:-1] for row in raw])
    if cols:
        solved = newton_chart([raw[i] for i in rows], tuple(range(len(cols))))
        for j, row in zip(cols, solved, strict=True):
            values[j] = row[-1]
    assert all(b - dot(row, values) == s
               for row, b, s in zip(matrix, rhs, slacks, strict=True))
    return tuple(values)


def certificate(matrix, rhs, dimension, limit):
    result = find_circuit(mother(matrix, rhs, dimension), len(rhs) + 1, len(rhs), limit)
    if result is None:
        return None
    side, witness, visits, component_size = result
    assert min(witness) >= 0 and witness[-1] == 1
    if side > 0:
        values = feasible_point(matrix, rhs, dimension, witness[:-1])
        assert all(dot(a, values) <= b for a, b in zip(matrix, rhs, strict=True))
    else:
        values = witness[:-1]
        assert all(dot(column, values) == 0 for column in zip(*matrix))
        assert dot(rhs, values) == -1
    return Feasibility(side, witness, values, visits, component_size)


def clipped_box(weights, target):
    n = len(weights)
    matrix = []
    rhs = []
    for i, a in enumerate(weights):
        matrix.extend(([int(i == j) for j in range(n)], [-int(i == j) for j in range(n)]))
        rhs.extend((0, a))
    matrix.append([-1] * n)
    rhs.append(F(target) + F(1, 4))
    return matrix, rhs


def basis_determinants(table, size):
    return {basis: det for basis in combinations(range(size), len(table))
            if (det := determinant(slots(table, basis)))}


def subset_marginal_checks():
    counts = Counter()
    for weights, target in (
        ((1, 1), 1), ((2, 5, 7, 7, 10), 12), ((2, 4, 6, 8), 3),
        ((1, 2, 4, 8, 16, 32), 39), ((1, 1, 2, 3), 0), ((3, 5, 8), 22),
    ):
        n = len(weights)
        matrix, rhs = clipped_box(weights, target)
        table = mother(matrix, rhs, n)
        u, v = len(rhs) - 1, len(rhs)
        home = (*range(0, 2 * n, 2), v)
        assert abs(determinant(slots(table, home))) == 1
        chart = newton_chart(table, home)
        assert chart == basis_tableau(table, home)
        block = slots(chart, [j for j in range(v + 1) if j not in home])
        assert block[-1][-1] == F(target) + F(1, 4)
        assert all(x in (0, -1) for row in block[:-1] for x in row)
        short = [*block[:-1], [F(0)] * len(block[-1])]
        # The chart differs from a {0,-1} table on the last row only.
        assert len(independent_rows([[x - y for x, y in zip(row, short_row, strict=True)]
                                     for row, short_row in zip(block, short, strict=True)])) == 1
        expected = sum(dot(bits, weights) == target for bits in product((0, 1), repeat=n))
        dets = basis_determinants(table, v + 1)
        atoms = {basis for basis, det in dets.items() if F(1, 4) <= abs(det) < F(1, 2)}
        assert len(atoms) == expected
        assert all(abs(dets[basis]) == F(1, 4) for basis in atoms)
        assert all(abs(det) >= F(3, 4) for basis, det in dets.items() if basis not in atoms)
        gram = [[dot(row, other) for other in table] for row in table]
        assert determinant(gram) == sum(det**2 for det in dets.values())
        assert 16 * sum(dets[basis]**2 for basis in atoms) == expected

        positive = set()
        observed = 0
        for zero_basis in combinations(range(v + 1), n):
            row = cocircuit(table, zero_basis, v + 1)
            if not row[v] or not row[u]:
                continue
            # Both queried determinants being nonzero forces one column per box pair.
            assert {j // 2 for j in zero_basis} == set(range(n))
            bits = [j % 2 for j in zero_basis]
            ratio = F(target) + F(1, 4) - dot(weights, bits)
            assert row[u] / row[v] == ratio and abs(row[v]) == 1
            ray = normalized_target(row, v)
            if ray is not None:
                positive.add(ray)
                observed += ray[u] < ray[v]
                x = feasible_point(matrix, rhs, n, ray[:-1])
                assert x == tuple(-a * bit for a, bit in zip(weights, bits, strict=True))
        assert len(positive) == sum(dot(bits, weights) <= target
                                    for bits in product((0, 1), repeat=n))
        assert observed == expected
        counts.update(instances=1, full_bases=len(dets), matching_atoms=expected,
                      positive_cofactor_rays=len(positive), checked_rank_one_charts=1)
    # Filtering the partition-matroid bases at sum 1 breaks the basis exchange axiom.
    surviving = {frozenset((0, 3)), frozenset((1, 2))}
    a, b = sorted(surviving, key=sorted)
    i = min(a - b)
    assert all((a - {i}) | {j} not in surviving for j in b - a)
    return dict(counts)


def square_weight_checks():
    reports = []
    for bits in (8, 40, 180):
        eps = F(1, 1 << bits)
        matrix = [(1, 0), (1, eps), (-1, 1), (-1, -1)]
        rhs = [1] * 4
        table = mother(matrix, rhs, 2)
        active = {(0, 1), (1, 2), (2, 3), (0, 3)}
        assert {t for t in combinations(range(4), 2)
                if normalized_target(cocircuit(table, t, 5), 4) is not None} == active
        x = (F(2, 3), F(3), F(5, 7), F(7, 8), F(13, 11))
        weights = {t: determinant(slots(table, (*t, 4)))**2 * x[t[0]] * x[t[1]] * x[4]
                   for t in active}
        ratio = 2 * eps / (1 + eps)
        assert weights[(0, 1)] * weights[(2, 3)] == ratio**2 * weights[(1, 2)] * weights[(0, 3)]
        total = sum(weights.values())
        assert 2 * min(weights[(0, 1)], weights[(2, 3)]) <= ratio * total

        k = 1 << bits
        rhs = [0, F(1, k**2), 1]
        table = mother([[-1], [1], [k]], rhs, 1)
        anchored = [determinant(slots(table, (i, 3)))**2 for i in range(3)]
        assert anchored == [1, 1, k**2]
        assert {i for i in range(3)
                if normalized_target(cocircuit(table, (i,), 4), 3) is not None} == {0, 1}
        reports.append({"coefficient_exponent": bits,
                        "cross_ratio": str(ratio),
                        "raw_mass_of_all_target_witnesses": str(F(2, k**2 + 2))})
    return reports


def certificate_checks():
    counts = Counter()
    examples = (
        ([], [], 2, 1), ([[]], [-2], 0, -1),
        ([[0], [0]], [0, 3], 1, 1), ([[0], [0]], [3, -1], 1, -1),
        ([[1], [-1], [0], [1]], [0, 0, 0, 0], 1, 1),
        ([[F(1, 2)], [-3]], [1, -7], 1, -1),
        ([[2, 1], [-1, 2]], [-3, F(1, 3)], 2, 1),
    )
    for matrix, rhs, n, side in examples:
        case = certificate(matrix, rhs, n, 64)
        assert case is not None and case.side == side
        counts.update(feasible=side > 0, farkas=side < 0, visits=case.visits)

    for a, d, b, e in product((-1, 0, 1), repeat=4):
        rows, bounds = [a, d], [b, e]
        lower = [F(y, x) for x, y in zip(rows, bounds, strict=True) if x < 0]
        upper = [F(y, x) for x, y in zip(rows, bounds, strict=True) if x > 0]
        feasible = not any(x == 0 and y < 0 for x, y in zip(rows, bounds, strict=True))
        if lower and upper:
            feasible &= max(lower) <= min(upper)
        case = certificate([[a], [d]], bounds, 1, 8)
        assert case is not None and (case.side > 0) == feasible
        counts.update(feasible=feasible, farkas=not feasible, visits=case.visits)

    matrix, rhs = [[-1], [1], [-1], [1]], [2, 2, 1, 1]
    assert certificate(matrix, rhs, 1, 1) is None
    later = certificate(matrix, rhs, 1, 16)
    assert later is not None and later.side == 1 and later.visits > 1

    high_rank = []
    for rank in (2, 4, 7):
        for side in (1, -1):
            dim = rank - 1
            matrix = [[-int(i == j) for i in range(dim)]
                      for j in [0] * rank + list(range(1, dim))]
            matrix.append([1] * dim)
            rhs = [0] * (len(matrix) - 1) + [side]
            size = len(rhs) + 1
            table = mother(matrix, rhs, dim)
            component, local, home = anchor_component(table, size, size - 1)
            assert len(component) == 2 * rank and len(table) == rank
            seen = set()
            for visit in basis_visits(local, size, home, 1 + rank**2):
                seen.add(visit.basis)
                assert visit.chart == basis_tableau(local, visit.basis)
            assert len(seen) == 1 + rank**2
            hit = certificate(matrix, rhs, dim, 1 + rank**2)
            assert hit is not None and hit.side == side
            high_rank.append({"rank": rank, "corank": rank, "bases": len(seen),
                              "side": side, "witness_basis": hit.visits})
    return {**counts, "cap_miss_then_hit": later.visits, "connected": high_rank}


def optimization_checks():
    original = [[1], [-1]]
    bounded = certificate(original, [3, -1], 1, 32)
    direction_rejected = certificate([*original, [-1]], [0, 0, -1], 1, 32)
    assert bounded is not None and bounded.side == 1
    assert direction_rejected is not None and direction_rejected.side == -1

    # Homogenized mixed feasibility of the original primal/dual optimal pair.
    dual_eq = [0, 1, -1, -1]
    value_eq = [-1, 3, -1, 0]
    optimal_rows = [
        [1, 0, 0, -3], [-1, 0, 0, 1], [0, -1, 0, 0], [0, 0, -1, 0],
        dual_eq, [-v for v in dual_eq], value_eq, [-v for v in value_eq],
        [1, -1, 0, -3], [-1, 0, -1, 1], [0, 0, 0, -1],
    ]
    pair = certificate(optimal_rows, [0] * 8 + [-1] * 3, 4, 1024)
    assert pair is not None and pair.side == 1
    x, y0, y1, scale = pair.certificate
    assert scale >= 1
    x, y0, y1 = x / scale, y0 / scale, y1 / scale
    assert 1 <= x <= 3 and min(y0, y1) >= 0
    assert y0 - y1 == 1 and 3*y0 - y1 == x == 3
    assert min(3 - x + y0, x - 1 + y1) > 0

    base = certificate([[-1]], [0], 1, 8)
    direction = certificate([[-1], [-1]], [0, -1], 1, 8)
    assert base is not None and base.side == 1 and base.certificate[0] >= 0
    assert direction is not None and direction.side == 1 and direction.certificate[0] > 0
    return {"optimal_value": str(x), "unbounded_direction": str(direction.certificate[0]),
            "optimal_pair_basis": pair.visits}


def floor_log2(value):
    k = value.numerator.bit_length() - value.denominator.bit_length()
    return k - int(value < F(2)**k)


def frozen_prior(features, cuts):
    cuts = sorted(cuts)
    leaf = {v: (bisect_left(cuts, v), bisect_right(cuts, v)) for v in features}
    leaf_counts = Counter()
    for v, weight in features.items():
        leaf_counts[leaf[v]] += weight
    budget = (sum(features.values()) - 1).bit_length()
    mass = {v: count * (1 << (budget - (leaf_counts[leaf[v]] - 1).bit_length()))
            for v, count in features.items()}
    total = sum(mass.values())
    assert 0 < total <= len(leaf_counts) * (1 << budget)
    for key, count in leaf_counts.items():
        value = sum(mass[v] for v in features if leaf[v] == key) / F(total)
        assert F(1, 2 * len(leaf_counts)) <= value <= F(2, len(leaf_counts))
        assert count > 0
    return leaf, leaf_counts, mass, total


def paid_catalogue_checks():
    counts = Counter()
    for matrix, rhs, truth in (
        ([[1], [1], [-1]], [0, 2, 1], 1),
        ([[1], [-1], [1]], [0, -1, 2], -1),
        ([[1], [-1], [1]], [0, 0, 2], 1),
    ):
        size = len(rhs) + 1
        table = mother(matrix, rhs, 1)
        volumes = basis_determinants(table, size)
        oriented = set()
        for basis in volumes:
            chart = newton_chart(table, basis)
            opposite, _ = dual_chart(chart, basis, size)
            for side, rows in ((1, chart), (-1, opposite)):
                for row in rows:
                    pivot = next(a for a in row if a)
                    oriented.add((side, tuple(F(a) / pivot for a in row)))
        menus = []
        valid = []
        features = Counter()
        for side, row in sorted(oriented):
            logs = [(i, floor_log2(abs(a))) for i, a in enumerate(row) if a]
            offset = 1 - min(b for _, b in logs)
            menus.append((side, F(1), tuple((i, b + offset) for i, b in logs)))
            valid.append(all(a >= 0 for a in row))
            features.update(b + offset for _, b in logs)
            features.update(a - b for _, a in logs for _, b in logs)

        k = 1
        while F(3, 2)**k <= len(menus):
            k += 1
        prices = []
        cuts = set()
        depth_ratio = dict.fromkeys(features, F(1))
        for _ in range(2 * k - 1):
            price, energy = circulation_price(menus, size)
            assert energy == sum(w * max([0, *(b - h*price[i] for i, b in menu)])
                                 for h, w, menu in menus)
            before, old_counts, cash, total = frozen_prior(features, cuts)
            cuts.update(h * p for p in price for h in (-1, 1))
            cuts.update(p - q for p in price for q in price)
            after, new_counts, _, _ = frozen_prior(features, cuts)
            for v in features:
                retained = sum(cash[z] for z in features if after[z] == after[v]) / F(total)
                contraction = F(new_counts[after[v]], old_counts[before[v]])
                assert 0 < contraction <= 1
                assert retained >= contraction / (2 * len(old_counts))
                depth_ratio[v] /= contraction
                assert depth_ratio[v] == F(sum(features.values()), new_counts[after[v]])
                counts["prior_mass_updates"] += 1
            scales = [F(2)**(-p) for p in price]
            basis = max(volumes, key=lambda b: abs(volumes[b]) * prod(scales[i] for i in b))
            scaled = [[a * s for a, s in zip(row, scales, strict=True)] for row in table]
            labels = exact_labels(newton_chart(scaled, basis), basis, F(1, 4096))
            gains = [menu_gain(h, menu, price, labels) for h, _, menu in menus]
            assert sum(w * gain for (_, w, _), gain in zip(menus, gains, strict=True)) <= 0
            for (h, _, menu), real, gain in zip(menus, valid, gains, strict=True):
                scores = [b - h*price[i] for i, b in menu]
                if real:
                    assert gain >= 0 and (max(scores) <= 0 or gain == 1)
                counts.update(payments=1, genuine_menu_updates=real,
                              zero_surplus_ties=max(scores) == 0)
            menus = [(h, w * (1 + F(gain, 2)), menu)
                     for (h, w, menu), gain in zip(menus, gains, strict=True)]
            assert all(w > 0 for _, w, _ in menus) and sum(w for _, w, _ in menus) <= len(menus)
            prices.append(price)
        p = median(prices)
        for (h, _, menu), real in zip(menus, valid, strict=True):
            if real:
                assert all(h*p[i] >= b for i, b in menu)
        check = certificate(matrix, rhs, 1, 16)
        assert check is not None and check.side == truth and truth*p[-1] > 0
        counts.update(instances=1, quotes=len(prices), expert_atoms=len(menus))
    return dict(counts)


def main():
    checks = {"subset_marginals": subset_marginal_checks(),
              "determinantal_priors": square_weight_checks(),
              "certificates": certificate_checks(),
              "optimization_reductions": optimization_checks(),
              "paid_catalogues": paid_catalogue_checks()}
    print(json.dumps(checks, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
