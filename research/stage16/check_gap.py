"""Exact checks of what bounded-order demand projections retain after set queries."""

from fractions import Fraction
from itertools import combinations, product
from math import comb


def subsets_of_size(m, size):
    return tuple(sum(1 << i for i in subset) for subset in combinations(range(m), size))


def reply_allows(support, demand, prices, positive_slots, side):
    scores = [(a - side * p, i) for i, (a, p) in enumerate(zip(demand, prices))
              if support & (1 << i)]
    top = max(score for score, _ in scores)
    return all(bool(positive_slots & (1 << i)) == (side == 1)
               for score, i in scores if score == top)


def support_query(m, group):
    # The final coordinate is the compulsory target, with demand and price zero.
    return tuple(-1 if group & (1 << i) else 1 for i in range(m)) + (0,)


def verify_local_projections(pool, m, order):
    for projected in subsets_of_size(m, order):
        observed = {row & projected for row in pool}
        assert len(observed) == 1 << order


def check_support_model():
    tested_rows = 0
    histories = 0
    for m in range(2, 9):
        anchor = 1 << m
        cube = tuple(range(anchor))
        demand = (0,) * (m + 1)
        positives_by_query = {}
        for group in range(1, anchor):
            prices = support_query(m, group)
            accepted = set()
            for row in cube:
                support = row | anchor
                valid = reply_allows(support, demand, prices, group, 1)
                assert valid == bool(row & group)
                assert reply_allows(support, demand, prices, group, -1)
                if valid:
                    accepted.add(row)
                tested_rows += 2
            positives_by_query[group] = accepted

        for order in range(1, min(4, m - 1) + 1):
            groups = subsets_of_size(m, order + 1)
            survivors = set(cube).intersection(*(positives_by_query[g] for g in groups))
            assert survivors == {row for row in cube if m - row.bit_count() <= order}
            assert len(survivors) == sum(comb(m, j) for j in range(order + 1))
            verify_local_projections(survivors, m, order)

            # Further singleton query. Its negative pool also stays at its initial size.
            for i in range(m):
                next_pool = survivors & positives_by_query[1 << i]
                assert Fraction(len(next_pool), len(survivors)) >= 1 - Fraction(order, m)
                assert len(positives_by_query[1 << i]) * 2 == len(cube)

            block_size = order + 1
            block_count = m // block_size
            disjoint = tuple(((1 << block_size) - 1) << (b * block_size)
                             for b in range(block_count))
            sparse = set(cube).intersection(*(positives_by_query[g] for g in disjoint))
            assert len(sparse) == ((1 << block_size) - 1) ** block_count * (1 << (m % block_size))
            verify_local_projections(sparse, m, order)
            histories += 2
    return tested_rows, histories


def check_full_binary_model():
    # Every slot is present. Bits encode numeric demand differences, not presence.
    tested_rows = 0
    for m in range(3, 8):
        cube = range(1 << m)
        support = (1 << (m + 1)) - 1
        for size in range(2, m):
            groups = subsets_of_size(m, size)
            survivors = set(cube)
            for group in groups:
                prices = tuple(0 if group & (1 << i) else 2 for i in range(m)) + (0,)
                for row in cube:
                    demand = tuple((row >> i) & 1 for i in range(m)) + (0,)
                    valid = reply_allows(support, demand, prices, group, 1)
                    assert valid == bool(row & group)
                    assert reply_allows(support, demand, prices, group, -1)
                    if not valid:
                        survivors.discard(row)
                    tested_rows += 2
            verify_local_projections(survivors, m, size - 1)
            assert len(survivors) == sum(comb(m, j) for j in range(size))
    return tested_rows


def guard_records(m):
    """Rows are (price, positive slots); the target is last."""
    pos = (m, m + 1)
    neg = (m + 2, m + 3)
    target = m + 4
    n = target + 1
    everything = (1 << n) - 1
    records = []
    for guard in (*pos, *neg):
        p = [0] * n
        positive_guard = guard in pos
        p[guard] = -4 if positive_guard else 4
        good = 1 << guard
        records.append((p, good if positive_guard else everything ^ good))
    for pair in (pos, neg):
        for guard, backup in (pair, pair[::-1]):
            sign = 1 if pair == pos else -1
            p = [0] * n
            p[guard], p[backup] = 4 * sign, -4 * sign
            good = (1 << guard) | (1 << backup)
            records.append((p, good if sign == 1 else everything ^ good))
    # Fix each surviving private guard's numeric difference to zero.
    for guard in (*pos, *neg):
        sign = 1 if guard in pos else -1
        for p_guard, right in ((-1, guard), (1, target)):
            p = [4 * sign] * n
            p[guard], p[target] = p_guard * sign, 0
            good = 1 << right
            records.append((p, good if sign == 1 else everything ^ good))
    return records


def market_records(m, graph, distinguished):
    pos = (m, m + 1)
    neg = (m + 2, m + 3)
    n = m + 5
    everything = (1 << n) - 1
    result = []
    for group in ([(j,) for j in range(m)] + list(graph)):
        p = [1] * m + [4] * 4 + [0]
        for i in group:
            p[i] = -1 if len(group) == 1 else 0
        result.append((p, sum(1 << i for i in group)))
    for i in range(m):
        if i == distinguished:
            continue
        p = [0] * n
        p[i] = 4
        for g in pos:
            p[g] = -4
        result.append((p, sum(1 << j for j in (*pos, i))))
    p = [0] * n
    p[distinguished] = 4
    for g in (*pos, *neg):
        p[g] = -4
    result.append((p, everything ^ sum(1 << j for j in (*neg, distinguished))))
    return result


def filter_rows(rows, records, sign):
    for p, good in records:
        def valid(row):
            terms = [(x - sign * y, i) for i, (x, y) in enumerate(zip(row, p)) if x is not None]
            peak = max(x for x, _ in terms)
            return all(bool((good >> i) & 1) == (sign == 1) for x, i in terms if x == peak)
        rows = [row for row in rows if valid(row)]
    return set(rows)


def check_hard_quotes():
    histories = 0
    value_checks = 0
    for m in range(1, 4):
        vertices = tuple(range(m))
        edges = tuple(combinations(vertices, 2))
        raw = [(*x, 0) for x in product((None, -1, 0, 1), repeat=m + 4)]
        guards = guard_records(m)
        pos = filter_rows(raw, guards, 1)
        neg = filter_rows(raw, guards, -1)
        for subset in range(1 << len(edges)):
            graph = [edge for i, edge in enumerate(edges) if subset & (1 << i)]
            covers = [bits for bits in product((0, 1), repeat=m) if all(bits[i] or bits[j] for i, j in graph)]
            for v in vertices:
                records = market_records(m, graph, v)
                plus = filter_rows(pos, records, 1)
                minus = filter_rows(neg, records, -1)
                assert plus == {(*bits, 0, 0, None, None, 0) for bits in covers}
                assert minus == {(*(b if i == v else None for i in vertices), None, None, 0, 0, 0)
                                 for b in (-1, 0, 1)}
                probability = Fraction(sum(bits[v] for bits in covers), len(covers))
                for price_twice in range(-4, 7):
                    x = Fraction(price_twice, 2)
                    expected = probability * max(0, 1 - x) + (1 - probability) * max(0, -x)
                    expected += sum(max(0, b + x) for b in (-1, 0, 1)) / Fraction(3)
                    p = [8] * m + [8, 8, -8, -8, 0]
                    p[v] = x
                    def mean(pool, side):
                        return sum(max(a - side * z for a, z in zip(row, p) if a is not None)
                                   for row in pool) / Fraction(len(pool))
                    assert mean(plus, 1) + mean(minus, -1) == expected
                    # Assign correct labels to every private coordinate and try both common sign patterns.
                    for t_plus in (True, False):
                        good = sum(1 << i for i in range(m + 2) if i != v)
                        good |= 1 << (m + 4 if t_plus else v)
                        left = Fraction(len(filter_rows(plus, [(p, good)], 1)), len(plus))
                        right = Fraction(len(filter_rows(minus, [(p, good)], -1)), len(minus))
                        abstract_left = sum((bits[v] < x if t_plus else bits[v] > x) for bits in covers)
                        abstract_right = sum((b > -x if t_plus else b < -x) for b in (-1, 0, 1))
                        assert left * right == Fraction(abstract_left * abstract_right, 3 * len(covers))
                    value_checks += 1
                histories += 1
    return histories, value_checks


if __name__ == "__main__":
    support_rows, histories = check_support_model()
    binary_rows = check_full_binary_model()
    hard_histories, hard_prices = check_hard_quotes()
    m, order = 64, 2
    n_survivors = sum(comb(m, j) for j in range(order + 1))
    missing_one = sum(comb(m - 1, j - 1) for j in range(1, order + 1))
    assert (n_survivors, n_survivors - missing_one) == (2081, 2017)
    print(f"optional support: {support_rows} signed row/query checks, {histories} histories")
    print(f"full support, binary demand differences: {binary_rows} signed row/query checks")
    print(f"forced-market construction: {hard_histories} graph/vertex histories, {hard_prices} exact price profiles")
    print(f"m=64, order=2: {n_survivors} / {1 << m} positive versions remain; "
          f"singleton retains {n_survivors - missing_one} / {n_survivors}")
