"""Exact finite checks of the forced-history survivor-count reductions."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def survives(demand, prices, good, sign=1, margin=0):
    scores = [(a - sign * p, i) for i, (a, p) in enumerate(zip(demand, prices))
              if a is not None]
    best = max(score for score, _ in scores)
    return all((i in good) == (sign == 1) for score, i in scores if best - score <= margin)


def quote(n, good, chosen_price, outside_price):
    return (0, *(chosen_price if i in good else outside_price for i in range(1, n + 1)))


def edge_profiles(demands, edges, queries, margin):
    """Count candidates by the set of individual edge records they satisfy."""
    profile = Counter()
    for demand in demands:
        mask = sum(1 << index for index, (edge, prices) in enumerate(zip(edges, queries))
                   if survives(demand, prices, edge, margin=margin))
        profile[mask] += 1
    return profile


def ordinary_profiles(n, edges):
    profile = Counter()
    for bits in product((0, 1), repeat=n):
        mask = sum(1 << index for index, (i, j) in enumerate(edges)
                   if bits[i - 1] or bits[j - 1])
        profile[mask] += 1
    return profile


def check_graphs(n, radius, width, margin=0):
    edges = list(combinations(range(1, n + 1), 2))
    room = (None, *range(1 - radius, radius))
    raw = [(0, *values) for values in product(room, repeat=n)]
    if radius == 1:
        good_pool = raw
        queries = [quote(n, edge, -1, 1) for edge in edges]
        for edge, prices in zip(edges, queries):
            assert all(survives(x, prices, edge, -1) for x in raw)
    else:
        low = radius - 2 * width
        shift = margin // 1
        guards = [((j,), quote(n, (j,), low - 1 - shift, radius - 1)) for j in range(1, n + 1)]
        good_pool = [x for x in raw if all(survives(x, p, good, margin=margin)
                                           for good, p in guards)]
        expected = {(0, *x) for x in product(range(low, radius), repeat=n)}
        assert set(good_pool) == expected
        queries = [quote(n, edge, radius - width - 1 - shift, radius - 1) for edge in edges]
        anchor_only = (0, *(None for _ in range(n)))
        assert all(survives(anchor_only, p, good, -1) for good, p in guards)
        assert all(survives(anchor_only, p, edge, -1) for edge, p in zip(edges, queries))
    profile = edge_profiles(good_pool, edges, queries, margin)
    ordinary = ordinary_profiles(n, edges)
    for graph in range(1 << len(edges)):
        survivors = sum(count for mask, count in profile.items() if graph & mask == graph)
        covers = sum(count for mask, count in ordinary.items() if graph & mask == graph)
        assert survivors == width**n * covers
    return 1 << len(edges)


def cover_masks(n, edges):
    return [mask for mask in range(1 << n)
            if all(mask & ((1 << i) | (1 << j)) for i, j in edges)]


def check_shares_and_clones(n):
    all_edges = list(combinations(range(n), 2))
    clones_per_vertex = n + 4
    choices = 2**clones_per_vertex - 1
    for enabled in range(1 << len(all_edges)):
        edges = [e for k, e in enumerate(all_edges) if enabled & (1 << k)]
        covers = cover_masks(n, edges)
        conditioned = covers
        all_ones_probability = Fraction(1)
        for j in range(n):
            after = [mask for mask in conditioned if mask & (1 << j)]
            prob = Fraction(len(after), len(conditioned))
            assert prob >= Fraction(1, 2)
            # Twice the positive utility at p_t=0, p_j=1/2, other p_i=1.
            utility_sum = sum(max([0, *(2 * ((mask >> k) & 1) - (1 if j == k else 2)
                                         for k in range(n))]) for mask in conditioned)
            assert prob == Fraction(utility_sum, len(conditioned))
            all_ones_probability *= prob
            conditioned = after
        assert all_ones_probability == Fraction(1, len(covers))
        sizes = [n - mask.bit_count() for mask in covers]
        peak = max(sizes)
        total = sum(choices**size for size in sizes)
        lost = sum(choices**size for size in sizes if size < peak)
        assert 8 * lost < total
    return 1 << len(all_edges)


def check_calibrated_margins():
    width = 8
    e = Fraction(1, 128)  # Upper bound; the paper uses much higher precision.
    # |f|<1/16 gives 2^(-1/8)>1/2, 2^(1/8)<2.
    assert Fraction(1, 2) - e > Fraction(1, 4)
    assert 2 * (Fraction(2, 2**width) + e) / (1 - e) < Fraction(1, 4)


def check_two_private_sides():
    from check_gap import filter_rows, guard_records

    # Slots are shared marker, private positive bit, private negative bit,
    # two positive guards, two negative guards, shared target.
    raw = [(*x, 0) for x in product((None, -1, 0, 1), repeat=7)]
    both = (1 << 8) - 1
    owner = []
    data_records = []
    for sign, private, guards, low in ((1, 1, (3, 4), 0), (-1, 2, (5, 6), -1)):
        p = [0] * 8
        p[private] = 4 * sign
        for g in guards:
            p[g] = -4 * sign
        rights = sum(1 << i for i in (*guards, private))
        owner.append((p, rights if sign == 1 else both ^ rights))

        def record(prices, good):
            q = [4] * 8
            q[7] = 0
            for slot, price in prices.items():
                q[slot] = price
            mask = sum(1 << i for i in good)
            return ([sign * price for price in q], mask if sign == 1 else both ^ mask)

        domains = []
        for j in (0, private):
            domains.append(record({j: low - 1}, (j,)))
            domains.append(record({j: low + 2}, (7,)))
        clause = record({0: low, private: low}, (0, private))
        implies = record({0: low - 2, private: low - 3}, (private,))
        data_records.append((domains, clause, implies))

    prepared = {h: filter_rows(raw, guard_records(3) + owner, h) for h in (1, -1)}
    for clause_on, imply_on in product((False, True), repeat=2):
        constraints = []
        for domains, clause, implies in data_records:
            constraints.extend(domains)
            if clause_on:
                constraints.append(clause)
            if imply_on:
                constraints.append(implies)
        bits = [(a, b) for a, b in product((0, 1), repeat=2)
                if (not clause_on or a or b) and (not imply_on or a <= b)]
        assert filter_rows(prepared[1], constraints, 1) == {
            (a, b, None, 0, 0, None, None, 0) for a, b in bits}
        assert filter_rows(prepared[-1], constraints, -1) == {
            (a - 1, None, b - 1, None, None, 0, 0, 0) for a, b in bits}


def check_hard_constant_contraction():
    checks = 0
    for n in range(1, 5):
        edges = list(combinations(range(n), 2))
        for enabled in range(1 << len(edges)):
            graph = [e for i, e in enumerate(edges) if enabled & (1 << i)]
            sizes = [n - mask.bit_count() for mask in cover_masks(n, graph)]
            for rho in (Fraction(1, 10), Fraction(1, 4), Fraction(99, 100)):
                eps = min(rho, 1 - rho) / 4
                D = 1
                while D < 4 / eps:
                    D *= 2
                b = 1
                while 2**b < 4 * D / eps:
                    b += 1
                ell = n + 2 * b + 4
                weight = 2**ell - 1
                zh = sum(weight**size for size in sizes)
                for k in range(1, n + 1):
                    s = ell * (k - 1) + n + b + 1
                    total = 2 * zh + 2**s - 1
                    def biased_high(missing):
                        return Fraction(total - missing, total - missing + D * missing)
                    pos_high = biased_high(2**(s - 1))
                    neg_high = biased_high(zh)
                    h = int(max(sizes) >= k)
                    mass_plus = pos_high if h else 1 - pos_high
                    mass_minus = 1 - neg_high if h else neg_high
                    assert min(mass_plus, mass_minus) >= 1 - eps
                    assert mass_plus * mass_minus > rho
                    assert (1 - mass_plus) * (1 - mass_minus) < rho
                    checks += 1
    return checks


if __name__ == "__main__":
    small = [sum(check_graphs(n, radius, 1) for n in range(1, 6)) for radius in (1, 2)]
    wide = sum(check_graphs(n, 16, 8) for n in range(1, 4))
    near = sum(check_graphs(n, 7, 2, margin) for margin in (2, Fraction(5, 2))
               for n in range(1, 4))
    shares = sum(check_shares_and_clones(n) for n in range(1, 6))
    check_calibrated_margins()
    check_two_private_sides()
    hard = check_hard_constant_contraction()
    print(f"graph transcripts R=1: {small[0]}, R=2: {small[1]}, R=16: {wide}")
    print(f"near-maximum transcripts at integer and fractional margins: {near}")
    print(f"share and clone identities: {shares} graphs; calibrated margin bounds: OK")
    print(f"two-sided private transcript gadgets: OK; constant contraction checks: {hard}")
