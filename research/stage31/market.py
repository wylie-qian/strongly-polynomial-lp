"""Recover every sign in a sparse batch with exact integer certificates."""

from collections import Counter
from itertools import product
import json
from math import isqrt
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage28.threshold_audit import cold_root
from research.stage30.market import audit_feedbacks, fixture, try_price
from research.stage30.ranks import centered, difference, dot, sign


def add_forms(*rows):
    counts = Counter()
    for row in rows:
        counts.update(dict(row))
    return tuple((index, c) for index, c in sorted(counts.items()) if c)


def first_primes(number):
    limit = max(4, 2 * number)
    while True:
        sieve = bytearray(b"\x01") * (limit + 1)
        sieve[0:2] = b"\x00\x00"
        for factor in range(2, isqrt(limit) + 1):
            if sieve[factor]:
                first = factor * factor
                sieve[first::factor] = b"\x00" * ((limit - first) // factor + 1)
        primes = [i for i, present in enumerate(sieve) if present]
        if len(primes) >= number:
            return tuple(primes[:number])
        limit *= 2


def product_tree(values):
    levels = [values]
    while len(levels[-1]) > 1:
        row = levels[-1]
        levels.append(tuple(row[i] * row[i + 1] if i + 1 < len(row) else row[i]
                            for i in range(0, len(row), 2)))
    return levels


def all_remainders(value, tree):
    residues = (value % tree[-1][0],)
    for level in reversed(tree[:-1]):
        residues = tuple(residues[i // 2] % modulus for i, modulus in enumerate(level))
    return residues


def quadratic(rows, values):
    """The production bit bound uses short-field matrix products for Gx."""
    gram = Counter()
    for _, row in rows:
        for i, a in row:
            for j, b in row:
                gram[i, j] += a * b
    return sum(c * values[i] * values[j] for (i, j), c in gram.items())


def recover_nonzeros(rows, values, tree, stats):
    """Identify all failing equations with one nonnegative integer certificate."""
    score = quadratic(rows, values)
    assert 0 <= score < tree[-1][0]
    if not score:
        return {}

    moduli = tree[0]
    field_columns = zip(*(all_remainders(x, tree) for x in values), strict=True)
    residues_by_prime = tuple(field_columns)
    errors = {}
    rounds = 0
    while score:
        prime_index = next(i for i, residue in enumerate(all_remainders(score, tree)) if residue)
        modulus = moduli[prime_index]
        short_values = residues_by_prime[prime_index]
        retained = []
        for index, row in rows:
            if dot(row, short_values) % modulus:
                error = dot(row, values)
                errors[index] = error
                score -= error * error
            else:
                retained.append((index, row))
        rounds += 1
        assert len(retained) < len(rows) and score >= 0
        stats["scanned_equations"] += len(rows)
        rows = retained

    stats["prime_scans"] += rounds
    stats["max_scans_in_block"] = max(stats["max_scans_in_block"], rounds)
    return errors


def batch_signs(atoms, forms, block, modulus=None, stats=None):
    """Return signs in request order, including true equalities."""
    if not forms:
        return []
    if stats is None:
        stats = Counter()
    bound = max(1, max(sum(abs(c) for _, c in row) for row in forms))
    if modulus is None:
        modulus = 2 * bound + 3
    assert block > 0 and modulus % 2 == 1 and modulus > 2 * bound
    radix = 1 << block
    width = max((abs(value).bit_length() for value in atoms), default=0) + 1
    high = ((width + block - 1) // block) * block
    packed = [format(x % (1 << high), f"0{high}b") for x in atoms]
    prior = tuple(-int(x < 0) for x in atoms)
    active = [(i, dot(row, prior)) for i, row in enumerate(forms)]
    result = [0] * len(forms)
    max_error = 3 * bound * radix
    count = (len(forms) * max_error * max_error).bit_length() + 1
    tree = product_tree(first_primes(count))

    for offset in range(0, high, block):
        if not active:
            break
        digits = tuple(int(bits[offset:offset + block], 2) for bits in packed)
        values = (*digits, radix, 1)
        short_values = tuple(x % modulus for x in values)
        rows, claims = [], {}
        stats["digit_blocks"] += 1
        for index, previous in active:
            row = forms[index]
            transition = (*row, (len(atoms), previous))
            claimed = centered(dot(transition, short_values), modulus)
            if abs(claimed) > bound:
                actual = dot(transition, values)
                assert abs(actual) > bound
                result[index] = sign(actual)
                stats["exact_decisions"] += 1
            else:
                claims[index] = claimed
                rows.append((index, (*transition, (len(atoms) + 1, -claimed))))
        stats["tested_equalities"] += len(rows)

        errors = recover_nonzeros(rows, values, tree, stats)
        active = []
        for index, claimed in claims.items():
            if index in errors:
                actual = claimed + errors[index]
                assert abs(actual) > bound
                result[index] = sign(actual)
                stats["recovered_aliases"] += 1
                stats["exact_decisions"] += 1
            else:
                active.append((index, claimed))

    for index, exact in active:
        result[index] = sign(exact)
    return result


def batch_rank(atoms, keys, block, modulus=None):
    """Sort implicit integer keys and give equal sums the same rank."""
    if not keys:
        return [], {}
    size = 1 << (len(keys) - 1).bit_length()
    forms = [*keys, *([()] * (size - len(keys)))]
    order = list(range(size))
    stats = Counter()
    span = 2
    while span <= size:
        stride = span // 2
        while stride:
            pairs = [(i, i ^ stride) for i in range(size) if i < (i ^ stride)]
            requests = [difference(forms[order[i]], forms[order[j]]) for i, j in pairs]
            signs = batch_signs(atoms, requests, block, modulus, stats)
            for (i, j), actual in zip(pairs, signs, strict=True):
                actual = actual or sign(order[i] - order[j])
                if (i & span == 0 and actual > 0) or (i & span != 0 and actual < 0):
                    order[i], order[j] = order[j], order[i]
            stats["sorting_comparisons"] += len(pairs)
            stride //= 2
        span *= 2
    order = [i for i in order if i < len(keys)]
    requests = [difference(keys[i], keys[j]) for i, j in zip(order, order[1:])]
    signs = batch_signs(atoms, requests, block, modulus, stats)
    ranks = [0] * len(keys)
    current = 0
    for index, actual in zip(order[1:], signs, strict=True):
        assert actual <= 0
        current += -actual
        ranks[index] = current
    return ranks, dict(stats)


def symbolic_cell_bids(atoms, cells, block):
    """Select the least potential in each physical box using symbolic shortest paths."""
    atom_order = sorted(range(len(atoms)), key=atoms.__getitem__)
    atom_rank = {index: rank for rank, index in enumerate(atom_order)}
    distances = []
    width = max((cell.slots + 1 for cell in cells), default=0)
    for cell in cells:
        tightest = {}
        for u, v, index in cell.edges:
            old = tightest.get((u, v))
            if old is None or atom_rank[index] < atom_rank[old]:
                tightest[u, v] = index
        table = {(u, v): ((index, 1),) for (u, v), index in tightest.items()}
        table.update({(u, u): () for u in range(cell.slots + 1)})
        distances.append(table)

    for k in range(width):
        proposals = []
        for cell, table in zip(cells, distances, strict=True):
            for u, v in product(range(cell.slots + 1), repeat=2):
                if u == k or v == k or (u, k) not in table or (k, v) not in table:
                    continue
                candidate = add_forms(table[u, k], table[k, v])
                old = table.get((u, v))
                if old is None:
                    table[u, v] = candidate
                else:
                    proposals.append((table, (u, v), candidate, difference(candidate, old)))
        signs = batch_signs(atoms, [comparison for *_, comparison in proposals], block)
        for (table, pair, candidate, _), comparison in zip(proposals, signs, strict=True):
            if comparison < 0:
                table[pair] = candidate

    return [tuple(difference(((cell.shift_id, 1),), table[u, 0])
                  for u in range(1, cell.slots + 1))
            for cell, table in zip(cells, distances, strict=True)]


def short_gauge(atoms, bids, rows, goods, limit, block):
    """Apply a common price shift when every actual commodity has small signed span."""
    keys, good_ids = [], []
    for (rep, _), options in zip(rows, bids, strict=True):
        for i, value in zip(rep.slots, options, strict=True):
            keys.append(tuple((j, c * rep.side) for j, c in value))
            good_ids.append(i)
    ranks, _ = batch_rank(atoms, keys, block)
    least, greatest = {}, {}
    for index, i in enumerate(good_ids):
        if i not in least or ranks[index] < ranks[least[i]]:
            least[i] = index
        if i not in greatest or ranks[index] > ranks[greatest[i]]:
            greatest[i] = index

    lifts = [0] * goods
    for i, index in least.items():
        low = dot(keys[index], atoms)
        high = dot(keys[greatest[i]], atoms)
        if high - low > 2 * limit:
            return None, (i, high - low)
        lifts[i] = low + limit

    modulus = 1 << (2 * limit).bit_length()
    short_atoms = tuple(x % modulus for x in atoms)
    short_lifts = [x % modulus for x in lifts]
    costs = [tuple(centered(dot(value, short_atoms) - rep.side * short_lifts[i], modulus)
                   for i, value in zip(rep.slots, options, strict=True))
             for (rep, _), options in zip(rows, bids, strict=True)]
    return costs, tuple(lifts)


def check_gauge():
    high = 1 << 4130
    passing = [(1, 1, ((0, high + 1),) * 6), (-1, 1, ((0, -high),) * 6)]
    rows, cuts, bound, atoms, cells = fixture(passing, offsets=(high, -high))
    bids = symbolic_cell_bids(atoms, cells, 127)
    assert [tuple(dot(form, atoms) for form in row) for row in bids] == [
        (high + 1,) * 6, (-high,) * 6]
    short, lifts = short_gauge(atoms, bids, rows, 1, 3, 127)
    assert lifts == (high + 3,) and short == [(-2,) * 6, (3,) * 6]
    cleared = try_price(rows, cuts, 1, bound, short, 0)
    assert cleared.status == "accepted" and high <= cleared.price[0] <= high + 1
    assert max(audit_feedbacks(rows, cleared.price)) == 0

    failing = [(1, 1, ((0, 0),) * 6), (1, 1, ((0, high),) * 6)]
    rows, cuts, bound, atoms, cells = fixture(failing)
    bids = symbolic_cell_bids(atoms, cells, 127)
    short, span = short_gauge(atoms, bids, rows, 1, 3, 127)
    assert short is None and span == (0, high)
    assert max(audit_feedbacks(rows, (high,))) == 0
    return {"accepted_wide_quote_bits": cleared.price[0].bit_length(),
            "short_absolute_max": 3, "rejected_commodity_span_bits": span[1].bit_length()}


def check_rank(atoms, keys, block, modulus=None):
    ranks, stats = batch_rank(atoms, keys, block, modulus)
    values = [dot(row, atoms) for row in keys]
    expected = {value: rank for rank, value in enumerate(sorted(set(values)))}
    assert ranks == [expected[value] for value in values]
    stats["distinct_ranks"] = len(expected)
    return stats


def check_seven_edges():
    rng = Random(31011)
    n = 3
    giant = 1 << 4100
    potentials = (0, giant - 7, -giant + 11)
    shifts = ((0, giant + 1, -giant), (0, -giant, giant + 2))
    atoms = []

    def install(value):
        index = len(atoms)
        atoms.append(value)
        return ((index, 1),)

    def negate(row):
        return tuple((index, -c) for index, c in row)

    unary = {(i, side): install(side * potentials[i])
             for i, side in product(range(n), (-1, 1))}
    pivot = {(event, j): install(shifts[event][j])
             for event, j in product(range(2), range(n))}
    internal = {(i, j): install(potentials[j] - potentials[i])
                for i, j in product(range(n), repeat=2)}
    clipped_lower = install(-giant)
    clipped_upper = install(giant)
    keys, checks = [()], []
    for _ in range(512):
        a, b, c, d, e, f, j = (rng.randrange(n) for _ in range(7))
        left_event, right_event = rng.randrange(2), rng.randrange(2)
        left_shift = shifts[left_event][j]
        right_shift = -shifts[right_event][j]
        raw_left = potentials[a] + left_shift
        raw_right = -potentials[f] + right_shift
        left = max(-giant, min(giant, raw_left))
        right = max(-giant, min(giant, raw_right))
        left_unary, left_pivot = unary[a, 1], pivot[left_event, j]
        right_unary, right_pivot = unary[f, -1], negate(pivot[right_event, j])
        if left != raw_left:
            left_unary, left_pivot = (clipped_lower if left < 0 else clipped_upper), ()
        if right != raw_right:
            right_unary, right_pivot = (clipped_lower if right < 0 else clipped_upper), ()
        keys.extend((add_forms(left_unary, internal[a, b], internal[b, c], internal[c, d]),
                     negate(add_forms(internal[d, e], internal[e, f],
                                      right_unary, left_pivot, right_pivot))))
        raw_cycle = left + right
        for i, k in zip((a, b, c, d, e), (b, c, d, e, f), strict=True):
            raw_cycle += potentials[k] - potentials[i]
        checks.append((raw_cycle, left != raw_left or right != raw_right, left_event != right_event))
    ranks, stats = batch_rank(atoms, keys, 127)
    for q, (expected, clipped, different_events) in enumerate(checks):
        assert sign(ranks[2 * q + 1] - ranks[2 * q + 2]) == sign(expected)
        stats["clipped_cycles"] = stats.get("clipped_cycles", 0) + clipped
        stats["different_exit_events"] = stats.get("different_exit_events", 0) + different_events
        label = ("negative_cycle_sums", "zero_cycle_sums", "positive_cycle_sums")[sign(expected) + 1]
        stats[label] = stats.get(label, 0) + 1
    return stats


def checks():
    rng = Random(31012)
    stress = {}
    for bits in (21, 149, 1049, 4099):
        atoms = [rng.getrandbits(bits) * rng.choice((-1, 1)) for _ in range(17)]
        atoms.extend((0, atoms[3], atoms[5] + 1, -atoms[7], -atoms[8] + atoms[2]))
        rows = [((3, 1),), ((18, 1),), ((5, 1),), ((19, 1),)]
        rows.extend(tuple((i, rng.choice((-1, 1))) for i in sorted(rng.sample(range(len(atoms)), 4)))
                    for _ in range(60))
        stress[bits] = check_rank(atoms, rows, 63, 101)

    # Force successive prime scans, with opposite signs and a true equality.
    base_modulus = 101
    atoms = []
    cumulative = base_modulus
    for i, p in enumerate(first_primes(11)):
        atoms.append((-1 if i % 2 else 1) * cumulative)
        cumulative *= p
    rows = [((i, 1),) for i in range(len(atoms))]
    atoms.extend((0, atoms[0]))
    rows.append(((0, 1), (len(atoms) - 1, -1)))
    rounds = Counter()
    assert batch_signs(atoms, rows, 161, base_modulus, rounds) == [sign(dot(row, atoms)) for row in rows]
    assert rounds["max_scans_in_block"] == rounds["recovered_aliases"] == 11

    # Three nested congruence filters within one rational dimension.
    dependent = Counter()
    repeated = [((0, a),) for a in (1, 2, -6)]
    assert batch_signs((base_modulus,), repeated, 16, base_modulus, dependent) == [1, 1, -1]
    assert dependent["max_scans_in_block"] == 3

    historical = cold_root(-1, 7)
    prices = tuple(x for price in historical["prices"] for x in price)
    history = check_rank(prices, [((i, 1),) for i in range(len(prices))] + [(), ((0, 1),)], 3)
    return {"width_stress": stress, "modular_aliases": dict(rounds),
            "same_rank_scans": dict(dependent), "seven_edges": check_seven_edges(),
            "actual_history": history, "actual_quotes": historical["prices"],
            "short_gauge": check_gauge()}


if __name__ == "__main__":
    print(json.dumps(checks(), sort_keys=True))
