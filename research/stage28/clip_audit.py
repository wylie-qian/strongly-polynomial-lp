"""Exact checks for clipping the analysis distribution of new pivots."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, lcm, prod
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.full_market import menu_gain
from research.stage25.charge import log_bounds
from research.stage27.decoder import ModularMotherChart, check_chart, exact_labels, pow2
from research.stage28.cash import count_bound
from research.stage28.clip import (TREES_WITH_CLIPPING, boosted_count,
                                    envelope_probabilities, vanished_mass)
from research.stage28.tree import TREES


def growth(tree):
    boost = tree.boost_root**2
    normal = 1 + (boost - 1) * tree.delta
    density = boost / normal
    return boost, normal, density, tree.decay / density


def hit(count, mass):
    return 1 - (1 - mass)**count


def tails(tree):
    k = tree.slots
    boost, _, density, beta = growth(tree)
    assert 1 / boost <= beta < 1
    mass = tree.delta * density
    kappa1 = (boost - 1 / beta) / (boost - 1)
    decimal_values = {6: ('.691', '.820', '.873'), 7: ('.718', '.834', '.883')}
    kappa2, kappa3, kappa4 = map(Q, decimal_values[k])
    for j, lower in enumerate((kappa2, kappa3, kappa4), 2):
        assert (1 / (boost - (boost - 1) * lower))**j < beta
    decimal_bounds = {6: ('.224557', '.087076', '.034094'),
                      7: ('.018203', '.006492', '.002326')}
    bounds = dict(zip(range(k - 2, k + 1), map(Q, decimal_bounds[k]), strict=True))
    for n, bound in bounds.items():
        b = (1 - kappa1) * mass / (kappa1 * (n - kappa1))
        a = mass - kappa1 * b
        assert 0 < b < mass / kappa1
        assert max(mass**n, a**n + n*a**(n - 1)*b,
                   count_bound(n, 2, kappa2, mass), count_bound(n, 3, kappa3, mass),
                   (mass / kappa4)**n) < bound
    lost = (1 - beta) * bounds[k]
    half_gap = 2 * hit(k, tree.delta / 2) - hit(k, tree.delta)
    assert half_gap > max(lost, k * tree.delta * (1 - beta) * bounds[k - 1])
    clipped_full_hit = (hit(k, tree.delta) - lost) / (1 - lost)
    assert clipped_full_hit > hit(k - 1, tree.delta)
    assert 1 - (1 - beta) * bounds[k - 2] > tree.decay
    return bounds, lost, clipped_full_hit


def product_mass(m, profile):
    return prod(m[i] for i in profile)


def weights(m, tree):
    """Coordinates are supplied in decreasing order of their residual."""
    boost, normal, _, _ = growth(tree)
    remaining, changed = tree.delta, []
    for mass in m:
        top = min(mass, remaining)
        remaining -= top
        changed.append((mass + (boost - 1) * top) / normal)
    assert not remaining and sum(changed) == 1
    return tuple(changed)


def clipped_law(m, child, tree):
    k, (_, _, density, beta) = tree.slots, growth(tree)
    kept = {}
    for profile in product(range(len(m)), repeat=k):
        kept[profile] = min(product_mass(child, profile),
                            beta * density**k * product_mass(m, profile))
    q = sum(kept.values())
    return {profile: mass / q for profile, mass in kept.items()}, q


def dictionary_transfers(tree, old, child, restored, clip, q, bounds):
    k, (_, _, density, beta) = tree.slots, growth(tree)
    comparisons = 0
    for width in (1, 2):
        for positions in combinations(range(k), width):
            marginal = Counter()
            for profile, mass in clip.items():
                marginal[tuple(profile[i] for i in positions)] += mass
            for prefix, mass in marginal.items():
                assert mass <= density**width * product_mass(old, prefix)
                assert mass >= (1 - (1 - beta) * bounds[k - width]) * product_mass(child, prefix) / q
                assert product_mass(restored, prefix) <= (density**2 / tree.decay) * mass
                comparisons += 3
    return comparisons


def counterexample(tree):
    k, (_, _, density, beta) = tree.slots, growth(tree)
    delta = tree.delta
    # These three classes stand for equal-weight populations at the root.
    # The support size need only be a multiple of the denominators shown.
    m = (delta / density, delta - delta / density, 1 - delta)
    support = lcm(*(value.denominator for value in m))
    assert 0 < m[0] < delta and sum(m) == 1
    child = weights(m, tree)
    assert child[0] == delta and sum(child[:2]) == density * delta
    restored = weights(child, tree)
    assert restored[0] == density * delta
    law, q = clipped_law(m, child, tree)
    ordinary_hit = hit(k, delta)
    actual_hit = sum(a for menu, a in law.items() if 0 in menu)
    assert q == 1 - (1 - beta) * (density * delta)**k
    assert 0 < actual_hit < ordinary_hit

    # Exact LP calibration on the three identical column types, on the
    # full-success heavy probe following the first heavy edge.
    proposal, returned = (-2, -1, -1), (-2, -2, -2)
    chart = ModularMotherChart(((Q(1), Q(1), Q(1)),), (0,))
    reply = chart.reply(returned)
    check_chart(chart, reply, [pow2(-x) for x in returned])
    labels = exact_labels(reply[0], reply[2], chart.eps)
    assert labels == (1, 1, 1)
    feedback = tuple(z if x == y else (x > y) - (x < y)
                     for x, y, z in zip(returned, proposal, labels, strict=True))
    assert feedback == (1, -1, -1)
    assert max(1 - x for x in returned) == 1 - proposal[0] == 3
    assert all(menu_gain(1, tuple((i, 0) for i in menu), proposal, feedback)
               == (1 if 0 in menu else -1) for menu in law)
    up, down = log_bounds(1 + tree.eta), log_bounds(1 - tree.eta)
    old_charge = ordinary_hit * up[0] + (1 - ordinary_hit) * down[0]
    new_charge = actual_hit * up[1] + (1 - actual_hit) * down[1]
    assert new_charge < old_charge

    replicated = (0,) * k
    reserve = tree.decay / (delta * density)
    new_active = (m[0] / delta) * law[replicated] / (reserve * m[0]**(k + 1))
    light_active = restored[0]**k / law[replicated]
    future = restored[0]**(k + 1) / (tree.decay * child[0]**(k + 1))
    baseline = density**k / beta
    assert new_active == density**k / q
    assert future == baseline and light_active == baseline * q
    assert new_active * light_active == baseline * density**k

    bounds, lost, bound_hit = tails(tree)
    marginal_checks = dictionary_transfers(tree, m, child, restored, law, q, bounds)
    return {'slots': k, 'original_hit': float(ordinary_hit), 'actual_clip_hit': float(actual_hit),
            'guaranteed_hit_at_full_band': float(bound_hit), 'maximum_removed_mass': float(lost),
            'future_ratio': float(future), 'restored_light_ratio': float(light_active),
            'heavy_current_ratio': float(new_active), 'support_size_in_mass_example': support,
            'strict_loss_in_local_log_charge': float(old_charge - new_charge),
            'one_and_two_slot_marginal_inequalities_checked': marginal_checks}


@dataclass(frozen=True)
class Interval:
    slot: int
    start: Q
    end: Q
    densities: tuple[Q, ...] = (Q(1),)
    boosted: tuple[bool, ...] = ()

    def mass(self, step):
        return (self.end - self.start) * self.densities[step]

    def update(self, start, end, factor, boosted):
        return Interval(self.slot, start, end, (*self.densities, self.densities[-1] * factor),
                        (*self.boosted, boosted))


def advance(intervals, order, tree):
    """Apply a full delta band and retain its atomic refinement for all previous steps."""
    _, normal, density, _ = growth(tree)
    remaining, refined = tree.delta, []
    for interval in sorted(intervals, key=lambda a: (order.index(a.slot), a.start)):
        mass = min(interval.mass(-1), remaining)
        cut = interval.start + mass / interval.densities[-1]
        remaining -= mass
        if cut > interval.start:
            refined.append(interval.update(interval.start, cut, density, True))
        if cut < interval.end:
            refined.append(interval.update(cut, interval.end, 1 / normal, False))
    assert remaining == 0 and sum(i.mass(-1) for i in refined) == 1
    return sorted(refined, key=lambda a: (a.slot, a.start))


def intervals_for(tree, orders):
    small = tree.delta / 1000
    intervals = [Interval(0, Q(0), small), Interval(1, small, Q(1, 2)),
                 Interval(2, Q(1, 2), Q(1))]
    for order in orders:
        intervals = advance(intervals, order, tree)
    return intervals


def words(atoms, width):
    """Use exact counts of ordered products of the refined point intervals."""
    return {w: factorial(width) // prod(factorial(c) for c in Counter(w).values())
            for w in combinations_with_replacement(range(atoms), width)}


def region(m, size, order):
    takes = [Q(0)] * len(m)
    for i in order:
        take = min(m[i], size)
        takes[i] = take / m[i]
        size -= take
    assert size == 0
    return takes


def hit_probability(word, region_fractions):
    return 1 - prod(1 - region_fractions[i] for i in word)


def exact_envelope(before, after, single, phase, boost, density):
    slopes = [density**phase / boost**j for j in range(len(single))]
    ratios = [y / x for x, y in zip(before, after, strict=True)]
    for threshold in {*slopes, *ratios}:
        direct = sum(m * max(0, r - threshold) for m, r in zip(before, ratios, strict=True))
        envelope = sum(w * max(0, s - threshold) / s for s, w in zip(slopes, single, strict=True))
        assert direct <= envelope
    return len(set(slopes) | set(ratios))


def direct_loss(single, width, clip, boost):
    return sum(mult * product_mass(single, w) * max(0, 1 - clip * boost**sum(w))
               for w, mult in words(len(single), width).items())


def reserve(tree, param):
    _, _, density, _ = growth(tree)
    if param is None:
        return tree.decay / (tree.delta * density)
    high_mass = tree.delta * density
    counts = boosted_count(tree.slots, high_mass, param.independent_weight)
    act = max(p / (comb(tree.slots, j) * tree.delta**j * (1 - tree.delta)**(tree.slots - j))
              for j, p in enumerate(counts))
    return act / (tree.delta * density**(tree.slots + 1) / tree.decay)


def check_cross_cut(param, capped, m, child, word_counts, cuts):
    """Audit both current routes and future reserves with a retained prefix."""
    p = param.tree
    _, _, density, _ = growth(p)
    source_reserve = reserve(p, param)
    comparisons = 0
    for target in (p.slots, p.slots - 1):
        child_param = TREES_WITH_CLIPPING.get(target)
        target_tree = child_param.tree if child_param else TREES[target]
        target_reserve = reserve(target_tree, child_param)
        assert target_tree.decay <= p.decay
        assert sum(m[i] for i in cuts) == p.delta and cuts
        current_bound = density**target / param.independent_weight
        heavy_bound = density**target / (p.delta * source_reserve)
        future_bound = density**(target + 1) * target_reserve / (p.decay * source_reserve)
        future_weights = [(target_reserve * target_tree.decay**(d-2), source_reserve * p.decay**(d-1))
                          for d in (2, 3, 5)]
        for word in word_counts:
            # Sorted multisets represent all orderings. The greatest lifted
            # mass comes from retaining positions with the largest density.
            positions = sorted(word, key=lambda i: child[i] / m[i], reverse=True)
            lifted = prod(child[i] for i in positions[:target]) * prod(m[i] for i in positions[target:])
            base = product_mass(m, word)
            assert lifted <= current_bound * capped[word]
            comparisons += 1
            for pivot in cuts:
                activated_child = lifted * m[pivot] / p.delta
                activated_parent = source_reserve * base * m[pivot]
                assert activated_child <= heavy_bound * activated_parent
                comparisons += 1
            for pivot in range(len(m)):
                for child_weight, parent_weight in future_weights:
                    assert lifted * child[pivot] * child_weight <= future_bound * base * m[pivot] * parent_weight
                    comparisons += 1
    return comparisons


def stratified_multistep(param):
    p = param.tree
    boost, normal, density, beta = growth(p)
    alpha, gamma = param.independent_weight, param.light_fraction
    transfer = density**p.slots / beta
    cap = gamma * transfer
    first_order = (1, 2, 0)
    light_orders = ((0, 1, 2), (0, 2, 1)) * 2
    point_intervals = intervals_for(p, (first_order, *light_orders))
    atom_count = len(point_intervals)
    word_counts = words(atom_count, p.slots)
    physical = [a.mass(0) for a in point_intervals]
    m0 = [a.mass(1) for a in point_intervals]
    high = {i for i, a in enumerate(point_intervals) if a.boosted[0]}
    high_mass = sum(m0[i] for i in high)
    assert high_mass == density * p.delta
    bands = [{i for i, a in enumerate(point_intervals) if a.boosted[j]}
             for j in range(1, len(light_orders) + 1)]
    assert all(left & right and left - right and right - left
               for left, right in zip(bands, bands[1:]))

    counts = boosted_count(p.slots, high_mass, alpha)
    actual_counts = Counter()
    initial = {}
    m0_word = {w: product_mass(m0, w) for w in word_counts}
    for word, multiplicity in word_counts.items():
        j = sum(i in high for i in word)
        actual_counts[j] += multiplicity * m0_word[word]
    act = max(counts[j] * high_mass**j * (1 - high_mass)**(p.slots - j)
              / (actual_counts[j] * p.delta**j * (1 - p.delta)**(p.slots - j))
              for j in range(p.slots + 1))
    for word in word_counts:
        j = sum(i in high for i in word)
        initial[word] = m0_word[word] * counts[j] / actual_counts[j]
        assert alpha * m0_word[word] <= initial[word] <= act * product_mass(physical, word)
    assert sum(word_counts[w] * mass for w, mass in initial.items()) == 1

    directions = (tuple(range(atom_count)), tuple(range(atom_count - 1, -1, -1)),
                  tuple(range(0, atom_count, 2)) + tuple(range(1, atom_count, 2)))
    query_masses = (p.delta/5, p.delta/2, 4*p.delta/5, p.delta)
    probes = stop_loss = cross_comparisons = generalized_checks = 0
    for order, mass in product(directions, query_masses):
        chosen = region(m0, mass, order)
        assert sum(mult * initial[w] * hit_probability(w, chosen)
                   for w, mult in word_counts.items()) >= hit(p.slots, mass)
        probes += 1

    nested = intervals_for(p, (first_order,) * (1 + len(light_orders)))
    current = initial
    loss_trace = []
    for t in range(1, len(light_orders) + 1):
        m = [a.mass(t + 1) for a in point_intervals]
        previous = [a.mass(t) for a in point_intervals]
        assert sum(previous[i] for i in bands[t - 1]) == p.delta
        beta_t = alpha * (cap / density**p.slots)**t
        table = envelope_probabilities(p.delta, normal, density, t)
        direct_table = Counter()
        for a in nested:
            direct_table[t - sum(a.boosted[1:t+1])] += a.mass(t + 1)
        assert tuple(direct_table[j] for j in range(t + 1)) == tuple(table)
        stop_loss += exact_envelope(m0, m, table, t, boost, density)

        upper_loss = vanished_mass(table, p.slots, beta_t, boost)
        fixed_loss = vanished_mass(table, p.slots - 1, beta_t, boost)
        nonnested_table = Counter()
        for a in point_intervals:
            nonnested_table[t - sum(a.boosted[1:t+1])] += a.mass(t + 1)
        actual_single = tuple(nonnested_table[j] for j in range(t + 1))
        for width in (1, p.slots - 1, p.slots):
            expected = direct_loss(table, width, beta_t, boost)
            assert vanished_mass(table, width, beta_t, boost) == expected
            assert direct_loss(actual_single, width, beta_t, boost) <= expected
            generalized_checks += 2
        word_m = {w: product_mass(m, w) for w in word_counts}
        raw = {w: min(word_m[w], cap * current[w]) for w in word_counts}
        total = sum(word_counts[w] * a for w, a in raw.items())
        assert total >= 1 - upper_loss >= gamma
        now = {w: a / total for w, a in raw.items()}
        missing = Counter()
        lower_envelope_loss = Q(0)
        for w, multiplicity in word_counts.items():
            envelope_point = min(word_m[w], alpha * cap**t * m0_word[w])
            lower_envelope_loss += multiplicity * (word_m[w] - envelope_point)
            assert raw[w] >= envelope_point and alpha * word_m[w] <= now[w] <= transfer * current[w]
            for i, times in Counter(w).items():
                missing[i] += multiplicity * (word_m[w] - raw[w]) * Q(times, p.slots)
        assert 1 - total <= lower_envelope_loss <= upper_loss
        assert all(missing[i] <= fixed_loss * m[i] for i in range(atom_count))
        if beta_t >= 1:
            assert now == word_m
        if t == 1:
            cross_comparisons += check_cross_cut(param, current, previous, m, word_counts, bands[t-1])
        current = now
        loss_trace.append((float(1 - total), float(upper_loss)))

        full_bound = (hit(p.slots, p.delta) - upper_loss) / (1 - upper_loss)
        for order, mass in product(directions, query_masses):
            chosen = region(m, mass, order)
            retained_hit = sum(mult * raw[w] * hit_probability(w, chosen) for w, mult in word_counts.items())
            assert hit(p.slots, mass) - retained_hit <= min(1 - total, p.slots * mass * fixed_loss)
            assert retained_hit / total >= (mass / p.delta) * full_bound
            probes += 1
    return {'slots': p.slots, 'atoms': atom_count, 'nonnested_lights': len(light_orders),
            'activation_and_light_hit_checks': probes, 'stop_loss_breakpoints': stop_loss,
            'cut_inequalities': cross_comparisons, 'generalized_loss_checks': generalized_checks,
            'actual_and_envelope_loss': loss_trace}


if __name__ == '__main__':
    assert all(growth(TREES[k])[3] < 1 / growth(TREES[k])[0] for k in (4, 5))
    print(json.dumps({'single_clip': [counterexample(TREES[k]) for k in (6, 7)],
                      'stratified': [stratified_multistep(p) for p in TREES_WITH_CLIPPING.values()]},
                     sort_keys=True))
