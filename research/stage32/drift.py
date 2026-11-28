"""Exact checks for cross-epoch partitions and projected label witnesses."""

from bisect import bisect_right, insort
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from math import lcm, prod
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import menu_gain
from research.stage25.calibration import Restart
from research.stage26.basis import pow2
from research.stage28.epoch import SeparatedMotherChart
from research.stage30.epoch import shortest_potentials
from research.stage31.epoch import Cuts, check_original_lp, labels_of, witness_demands
from research.stage31.rates import schedule


class AffineCuts:
    """Slow exact reference for an ordered tree of cuts in reference coordinates."""

    def __init__(self, low, high):
        self.low = low
        self.high = high
        self.multiplier = 1
        self.offset = 0
        self.keys = [F(low), F(high)]

    def insert(self, cut):
        if self.low <= cut <= self.high:
            key = F(cut - self.offset, self.multiplier)
            index = bisect_right(self.keys, key)
            if not index or self.keys[index - 1] != key:
                self.keys.insert(index, key)

    def rebase(self, multiplier, offset):
        assert isinstance(multiplier, int) and multiplier >= 1
        self.multiplier *= multiplier
        self.offset = multiplier * self.offset + offset
        self.insert(self.low)
        self.insert(self.high)

    def interval(self, value):
        assert self.low <= value < self.high
        index = bisect_right(self.keys, F(value - self.offset, self.multiplier))
        left, right = self.keys[index - 1:index + 1]
        endpoints = tuple(key * self.multiplier + self.offset for key in (left, right))
        assert all(x.denominator == 1 for x in endpoints)
        return tuple(map(int, endpoints))

    def length_at(self, value):
        left, right = self.interval(value)
        return right - left


def directions(demands):
    values = {(i,): a for i, a in demands.items()}
    values.update({(i, j): a - b for i, a in demands.items() for j, b in demands.items()})
    return values


def direction_law(demands, k, future_mass):
    """Count direction occurrences, as in the full-root product proof."""
    empirical = Counter(demands)
    size = len(demands)
    weights = Counter({a: F(k * count, size) for a, count in empirical.items()})
    pair_weight = F(k * (k - 1), 2) + future_mass * F(k * (k + 1), 2)
    for a, count_a in empirical.items():
        for b, count_b in empirical.items():
            weights[a - b] += pair_weight * F(count_a * count_b, size * size)
    return +weights


def enumerated_law(demands, k, future_mass):
    weights = Counter()
    for with_pivot, total in ((False, F(1)), (True, future_mass)):
        for sample in product(demands, repeat=k + int(with_pivot)):
            amount = total / len(demands) ** len(sample)
            if with_pivot:
                pivot = sample[-1]
                values = tuple(a - pivot for a in sample[:-1])
            else:
                values = sample
            for a in values:
                weights[a] += amount
            for i, j in combinations(range(k), 2):
                weights[values[i] - values[j]] += amount
    return +weights


def weighted_product(lengths, weights):
    scale = lcm(*(weight.denominator for weight in weights.values()))
    return prod(lengths[v] ** int(weight * scale) for v, weight in weights.items()), scale


def check_laws():
    counts = Counter()
    rng = Random(321)
    future_mass = F(3, 2)
    for k, size in product((2, 3), range(2, 6)):
        for _ in range(20):
            old = tuple(rng.randrange(5, 15) for _ in range(size))
            permuted = tuple(reversed(old))
            law = direction_law(old, k, future_mass)
            assert law == enumerated_law(old, k, future_mass)
            assert law == direction_law(permuted, k, future_mass)
            cuts = Cuts(-16, 33)
            for cut in rng.sample(range(-15, 32), 12):
                cuts.insert(cut)
            old_values = directions(dict(enumerate(old)))
            new_values = directions(dict(enumerate(permuted)))
            counts['positive_matched_slot_rises'] += sum(
                cuts.length_at(new_values[key]) > cuts.length_at(value)
                for key, value in old_values.items())
            lengths = {value: cuts.length_at(value) for value in law}
            # Couple along equal numeric features, even with changed physical slot identities.
            assert weighted_product(lengths, law) == weighted_product(
                lengths, direction_law(permuted, k, future_mass))
            counts['laws'] += 1

    # At a fixed dictionary version, an ordered coupling minimizes positive log increase.
    for sample in product(range(1, 4), repeat=6):
        old, new = sorted(sample[:3]), sorted(sample[3:])
        cost = prod(max(F(1), F(y, x)) for x, y in zip(old, new, strict=True))
        assert cost == min(prod(max(F(1), F(y, x)) for x, y in zip(old, p, strict=True))
                           for p in permutations(new))
        counts['ordered_couplings'] += 1
    assert counts['positive_matched_slot_rises'] > 0
    return dict(counts)


def check_rebasing():
    counts = Counter()
    rng = Random(322)
    low, high = -511, 513
    for _ in range(30):
        lazy = AffineCuts(low, high)
        eager = [low, high]
        for _ in range(8):
            for cut in rng.sample(range(low + 1, high), 15):
                lazy.insert(cut)
                if cut not in eager:
                    insort(eager, cut)
            def eager_leaf(value):
                index = bisect_right(eager, value)
                return eager[index - 1], eager[index]
            old_leaves = {v: eager_leaf(v) for v in range(low, high)}
            assert all(lazy.interval(v) == endpoints for v, endpoints in old_leaves.items())
            multiplier, offset = rng.randrange(1, 6), rng.randrange(-1100, 1101)
            lazy.rebase(multiplier, offset)
            mapped = {multiplier * cut + offset for cut in eager}
            eager = sorted({low, high} | mapped)
            assert all(lazy.interval(v) == eager_leaf(v) for v in range(low, high))
            for v, (a, b) in old_leaves.items():
                mapped_v = multiplier * v + offset
                if low <= mapped_v < high:
                    assert lazy.length_at(mapped_v) <= multiplier * (b - a)
                    counts['leaf_bounds'] += 1
            counts['rebases'] += 1
    return dict(counts)


def require_band(history, support, demands, side):
    for price, labels in history:
        scores = {i: demands[i] - side * price[i] for i in support}
        best = max(scores.values())
        assert all(labels[i] == side for i, value in scores.items() if value >= best - 2)


def project_labels(histories, supports, pivots, side, bound, same=(), leaves=()):
    """The selected correct winners and prescribed leaves give integer difference bounds."""
    vertices = ((e, i) for e, support in enumerate(supports) for i in support)
    ids = {vertex: j for j, vertex in enumerate(vertices, 1)}
    bounds = {}

    def impose(left, right, value):
        edge = (left, right)
        proposed = (F(value), False)
        bounds[edge] = min(bounds.get(edge, proposed), proposed)

    for idx in ids.values():
        impose(0, idx, bound)
        impose(idx, 0, -1)
    for e, (history, support, chosen) in enumerate(zip(histories, supports, pivots, strict=True)):
        for (price, labels), j in zip(history, chosen, strict=True):
            assert j in support and labels[j] == side
            for i in support:
                if labels[i] != side:
                    impose(ids[e, j], ids[e, i], side * (price[i] - price[j]) - 3)
    for old, new in same:
        impose(ids[old], ids[new], 0)
        impose(ids[new], ids[old], 0)
    for e, key, (lower, upper) in leaves:
        front = ids[e, key[0]]
        back = ids[e, key[1]] if len(key) == 2 else 0
        impose(back, front, upper - 1)
        impose(front, back, -lower)
    potentials = shortest_potentials(len(ids) + 1, bounds)
    if potentials is None:
        return None
    assert all(value.denominator == 1 for value in potentials)
    answer = [{i: int(potentials[ids[e, i]] - potentials[0]) for i in support}
              for e, support in enumerate(supports)]
    for history, support, demands in zip(histories, supports, answer, strict=True):
        assert all(1 <= value <= bound for value in demands.values())
        require_band(history, support, demands, side)
    for old, new in same:
        assert answer[old[0]][old[1]] == answer[new[0]][new[1]]
    for e, key, (lower, upper) in leaves:
        assert lower <= directions(answer[e])[key] < upper
    return answer


class QuoteRun:
    """Small independently cleared menus, with fresh real calibration at every attempted price."""

    def __init__(self, rows, basis):
        self.chart = SeparatedMotherChart(rows, basis)
        self.chart.short.base_residual = 32
        self.frames = {}
        self.fixed = {}
        self.attempts = []
        self.wallet_checks = 0

    def register(self, key, cut):
        bound = 1 << 18
        if key not in self.frames:
            self.frames[key] = AffineCuts(-bound, bound + 1)
            self.fixed[key] = Cuts(-bound, bound + 1)
        for border in (cut, cut + 1):
            self.frames[key].insert(border)
            self.fixed[key].insert(border)

    def attempt(self, price):
        menus = []
        for h in (1, -1):
            for size in (1, 2):
                for slots in combinations_with_replacement(range(self.chart.n), size):
                    menus.append((h, F(1), tuple((i, h * price[i]) for i in slots)))
                    if size == 2:
                        i, j = slots
                        for front, back in ((i, j), (j, i)):
                            self.register((h, front, back), h * (price[front] - price[back]))
                    else:
                        self.register((h, slots[0]), h * price[slots[0]])
        # The one-slot opposing anchors give a unique minimum at the proposed price.
        assert circulation_price(menus, self.chart.n)[0] == price
        learned_before = set(self.chart.learned)
        try:
            short = self.chart.reply(price)
        except Restart:
            additions = set(self.chart.learned) - learned_before
            assert len(additions) == 1
            self.attempts.append((price, None, next(iter(additions))))
            return None
        labels = labels_of(self.chart, short)
        self.attempts.append((price, labels, None))
        assert learned_before == set(self.chart.learned)
        gains = [menu_gain(h, menu, price, labels) for h, _, menu in menus]
        assert all(gain <= 0 for gain in gains)
        assert all(0 < 1 + F(1, 8) * gain <= 1 for gain in gains)
        self.wallet_checks += len(gains)
        return labels

    def rebase(self, factor, shifts):
        for (h, i, *j), frame in self.frames.items():
            offset = shifts[h][i] - shifts[h][j[0]] if j else shifts[h][i]
            frame.rebase(factor, offset)


def check_dense_prefix():
    a, eps = pow2(-10400), pow2(-640)
    rows = ((1, 0, a, a**2, a**3, a**4, a, a), (0, 1, 1, 1, 1, 1, 1, 1 + eps))
    run = QuoteRun(rows, (0, 1))
    chart = run.chart
    n = chart.n
    zero = (0,) * n
    offset = 1 << 16
    support = (0, 2, 3, 4, 5, 6, 7)
    assert not chart.learned and not run.frames and not run.attempts
    assert run.attempt(zero) is None and chart.learned == [(1, 2)]
    first = run.attempt(zero)
    assert first is not None
    old_proxy = int(chart.decoded[1, 2])
    balance = (0, 0, old_proxy, 0, 0, 0, 0, 0)
    second = run.attempt(balance)
    assert second is not None
    old = dict(zip(support, witness_demands(chart, (1,), 0, support, offset), strict=True))
    steer = tuple(int(chart.decoded[1, i]) - chart.spec.gap_budget - 1 if i in (6, 7) else 0
                  for i in range(n))
    assert run.attempt(steer) is None and chart.learned == [(1, 2), (6, 7)]
    assert chart.ask([(1, 2)], learn=False)
    new_proxy = int(chart.decoded[1, 2])
    factor, residual = divmod(new_proxy, old_proxy)
    assert factor == 16 and not residual
    new = dict(zip(support, witness_demands(chart, (1,), 0, support, offset), strict=True))
    assert sum(old[i] != new[i] for i in support) == 6
    assert all(new[i] == offset + factor * (old[i] - offset) for i in support)
    old_vals, new_vals = directions(old), directions(new)
    widths = {d: run.frames[1, *d].length_at(v) for d, v in old_vals.items()}
    run.rebase(factor, {h: ((1 - factor) * offset,) * n for h in (1, -1)})
    for d, v in new_vals.items():
        assert run.frames[1, *d].length_at(v) <= factor * widths[d]
    pair = (1, 2, 0)
    assert widths[2, 0] == 1
    fixed_width = run.fixed[pair].length_at(new_proxy)
    moved_width = run.frames[pair].length_at(new_proxy)
    assert fixed_width > 1000 and moved_width == factor

    third = run.attempt(steer)
    fourth = run.attempt(balance)
    assert third is not None and fourth is not None
    histories = (((zero, first), (balance, second)), ((steer, third), (balance, fourth)))
    for history, demands in zip(histories, (old, new), strict=True):
        require_band(history, support, demands, 1)
    same = [((0, i), (1, i)) for i in support]
    # An alternative integer assignment additionally fits every real label at once.
    projected = project_labels(histories, (support, support), ((0, 0), (0, 0)), 1,
                               2 * offset, same=same, leaves=((0, (0,), (offset, offset + 1)),))
    assert projected is not None and projected[0] == projected[1]
    # For target 6 the other nonnegative row is a second true circuit.
    alternative = (1, 2, 3, 4, 5, 6, 7)
    assert rows[0][0] == 1 and rows[1][0] == 0 and all(rows[1][i] > 0 for i in alternative)
    moved = ({i: offset + j for j, i in enumerate(support)},
             {i: offset + (j + 1) % len(alternative) for j, i in enumerate(alternative)})
    assert all(moved[0][i] != moved[1][i] for i in set(support) & set(alternative))
    for history, supports, demands in zip(histories, (support, alternative), moved, strict=True):
        assert 6 in supports
        require_band(history, supports, demands, 1)
    assert direction_law(tuple(moved[0].values()), 6, F(3, 2)) == direction_law(
        tuple(moved[1].values()), 6, F(3, 2))
    assert check_original_lp(rows, 0, point=(0,)) == 'primal_point'
    # Row 0 is a circuit: vanishing at slot 1 cuts the row space down to this line.
    assert rows[1][1] == 1 and rows[0][1] == 0 and all(rows[0][i] > 0 for i in support)
    return {'full_attempt_prefix': run.attempts, 'side': 1, 'support': support,
            'proxy_multiplier': factor, 'moved_anchor_relative_demands': 6,
            'old_pair_length': widths[2, 0], 'same_market_frame_pair_length': fixed_width,
            'rebased_pair_length': moved_width, 'fixed_compatible_demand': projected[0],
            'switched_circuit_target': 6, 'switched_circuit_supports': (support, alternative),
            'switched_support_direction_law_is_unchanged': True,
            'market_checks': run.wallet_checks, 'certificate': 'primal_point'}


def check_opposite_labels(side):
    a, eps = pow2(-10400), pow2(-640)
    rows = ((1, side * a, 0, 0, 0, 0), (0, 0, 1, 0, 1, 1), (0, 0, 0, 1, 1, 1 + eps))
    run = QuoteRun(rows, (0, 2, 3))
    chart = run.chart
    zero = (0,) * chart.n
    key = (1, 2, 3)
    assert not chart.learned and not run.attempts and not run.frames
    assert run.attempt(zero) is None and chart.learned == [key]
    first = run.attempt(zero)
    assert first is not None
    old = int(chart.decoded[key])
    repeated = (0, 2 * old, 0, 0, 0, 0)
    second = run.attempt(repeated)
    assert second is not None
    steer = (0, 0, 0, 0, -chart.spec.gap_budget - 1, -chart.spec.gap_budget - 1)
    assert run.attempt(steer) is None and chart.learned == [key, (0, 4, 5)]
    assert chart.ask([key], learn=False)
    new = int(chart.decoded[key])
    assert new == 16 * old
    offset = 1 << 16
    true_demands = ({0: offset, 1: offset + side * proxy} for proxy in (old, new))
    old_demands, new_demands = true_demands
    old_values = directions(old_demands)
    old_widths = {d: run.frames[side, *d].length_at(v) for d, v in old_values.items()}
    run.rebase(16, {h: (-15 * offset,) * chart.n for h in (1, -1)})
    for direction, value in directions(new_demands).items():
        assert run.frames[side, *direction].length_at(value) <= 16 * old_widths[direction]
    third = run.attempt(steer)
    fourth = run.attempt(repeated)
    assert third is not None and fourth is not None
    assert second[:2] == (-1, 1) and fourth[:2] == (1, -1)
    assert chart.decoded[key] == new
    support = (0, 1)
    witness = (1, a) if side == 1 else (a, 1)
    assert min(witness) > 0
    if side == -1:
        assert sum(x * y for x, y in zip(witness, rows[0][:2], strict=True)) == 0
    histories = (((zero, first), (repeated, second)), ((steer, third), (repeated, fourth)))
    for history, demands in zip(histories, (old_demands, new_demands), strict=True):
        require_band(history, support, demands, side)
    pivots = tuple(tuple(next(i for i in support if labels[i] == side) for _, labels in history)
                   for history in histories)
    assert project_labels(histories, (support, support), pivots, side, 2 * offset) is not None
    same = [((0, i), (1, i)) for i in support]
    assert project_labels(histories, (support, support), pivots, side, 2 * offset, same=same) is None
    certificate = check_original_lp(rows, 0, point=(0, 0) if side > 0 else None,
                                    y=(0, 1, 0, 0, 0, 0))
    return {'full_attempt_prefix': run.attempts, 'side': side, 'repeat_price': repeated,
            'old_and_new_proxy': (old, new), 'single_fixed_witness_is_impossible': True,
            'market_checks': run.wallet_checks, 'certificate': certificate}


def checks():
    models = ('mixed', 'market_bits')
    base = {model: schedule(model)['total'] for model in models}
    conditional = {model: schedule(model, revoked_power=5)['total'] for model in models}
    peak = {model: schedule(model)['peak_per_quote'] for model in models}
    assert base == {'mixed': '42.174888893', 'market_bits': '42.227919627'}
    assert conditional == {'mixed': '41.174888893', 'market_bits': '41.227919627'}
    assert set(peak.values()) == {'20.250000000'}
    return {'direction_laws': check_laws(), 'lazy_affine_cuts': check_rebasing(),
            'dense_cold_prefix': check_dense_prefix(),
            'opposite_labels_cold_prefixes': [check_opposite_labels(h) for h in (1, -1)],
            'base_exponents': base, 'conditional_exponents': conditional, 'peak': peak}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
