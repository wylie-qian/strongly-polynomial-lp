"""Exact wallet certificates for reusing an already settled price subtree."""

from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
import json
from math import ceil
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage15.block_intervals import solve_square
from research.stage15.check_cactus import independent_rows
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import menu_gain
from research.stage25.calibration import basis_tableau
from research.stage27.decoder import Restart, pow2
from research.stage27.rates import decimal9
from research.stage28.cash import original_certificate
from research.stage28.tree import FEE
from research.stage29.pay import feedback
from research.stage33 import paths as stage33


def dot(left, right):
    return sum(a*b for a, b in zip(left, right, strict=True))


def proportional_tube(old, new, radius):
    ratios = tuple(b/a for a, b in zip(old, new, strict=True))
    low, high = min(ratios), max(ratios)
    return high*(1-radius) <= low*(1+radius)


def relative_margin(rows, reference):
    radius = Q(1)
    for row in rows:
        positive = sum(a*v for a, v in zip(row, reference, strict=True) if a > 0)
        negative = -sum(a*v for a, v in zip(row, reference, strict=True) if a < 0)
        assert positive <= negative
        if positive+negative:
            radius = min(radius, (negative-positive)/(negative+positive))
    return radius


@dataclass(frozen=True)
class RealQuote:
    proposal: tuple
    opened: dict
    sent: dict
    active: dict


@dataclass(frozen=True)
class Template:
    keys: tuple
    reference: tuple
    terminal_factor: tuple
    returned_price: tuple
    actual_rows: tuple
    clearing_rows: tuple
    tube_radius: Q
    quote_count: int

    def check(self, wallet):
        weights = tuple(wallet[key] for key in self.keys)
        tube = proportional_tube(self.reference, weights, self.tube_radius)
        actual = all(dot(row, weights) <= 0 for row in self.actual_rows)
        clears = all(dot(row, weights) <= 0 for row in self.clearing_rows)
        assert not tube or actual
        assert not clears or actual
        return actual, clears, tube

    def refund(self, wallet):
        return {key: wallet[key]*factor for key, factor in
                zip(self.keys, self.terminal_factor, strict=True)}

    def terminal_accepts(self, wallet):
        weights = tuple(wallet[key] for key in self.keys)
        return dot(weights, self.terminal_factor) <= sum(weights)


@dataclass(frozen=True)
class WholeProbe:
    previous: RealQuote
    child: Template
    factor: tuple

    def try_quote(self, wallet):
        key_order = self.child.keys
        if dot((wallet[k] for k in key_order), self.factor) > sum(wallet.values()):
            return None
        sent = {k: wallet[k]*self.previous.sent[k]/self.previous.opened[k] for k in key_order}
        if not self.child.terminal_accepts(sent):
            return None
        return self.previous.proposal, sent, self.previous.active


def compile_template(first, final, returned, quoted, completed):
    keys = tuple(first)
    one, every = [], []
    count = 0
    for path, children, _ in completed:
        for probe in children:
            quote = quoted[path].popleft()
            assert quote.proposal == probe.proposal
            coeff = {key: (quote.opened[key]-quote.sent[key])*eta/first[key]
                     for key, (eta, _) in quote.active.items()}

            def row(direction, fee):
                return tuple(coeff[key]*(menu_gain(key[0], quote.active[key][1],
                                                   probe.proposal, direction)-fee)
                             if key in coeff else Q(0) for key in keys)

            chosen = feedback(probe.proposal, probe.raw, probe.labels)
            one.append(row(chosen, FEE))
            every.extend(row(v, Q(0)) for v in product((-1, 1), repeat=len(returned)))
            count += 1
    assert not any(quoted.values())
    base = tuple(first[key] for key in keys)
    return Template(keys, base, tuple(final[key]/first[key] for key in keys),
                    returned, tuple(one), tuple(every), relative_margin(one, base), count)


class ReplayMarket(stage33.ColdMarket):
    """Reuse only complete children of the root, so templates never overlap."""

    def __init__(self, side, reuse, whole_probe=False):
        super().__init__(50, side, (-100, 100), (5, 1, 1, 1, 1))
        self.reuse = reuse
        self.whole_probe = whole_probe
        self.templates = {}
        self.old_probes = {}
        self.previous_root = None
        self.recording = None

    def forget_epoch(self):
        self.templates.clear()
        self.old_probes.clear()
        self.previous_root = None

    def quote(self, path, wealth):
        if self.whole_probe and not path:
            if self.previous_root is not None:
                old = self.previous_root
                child = self.templates[(old.proposal,)]
                factor = tuple(wealth[k]/old.opened[k] for k in child.keys)
                self.old_probes[old.proposal] = WholeProbe(old, child, factor)
            for probe in self.old_probes.values():
                quote = probe.try_quote(wealth)
                if quote is not None:
                    price, sent, active = quote
                    self.templates[(price,)] = probe.child
                    self.previous_root = RealQuote(price, wealth, sent, active)
                    self.counts['reused_root_probes'] += 1
                    return price, sent, active
        price, sent, active = super().quote(path, wealth)
        self.counts['physical_market_clears'] += 1
        if self.whole_probe and not path:
            self.previous_root = RealQuote(price, wealth, sent, active)
        if self.recording is not None:
            self.recording[path].append(RealQuote(price, wealth, sent, active))
        return price, sent, active

    def visit(self, path, wealth, stop, use_support):
        if len(path) != 1:
            return super().visit(path, wealth, stop, use_support)
        template = self.templates.get(path)
        if template is not None:
            actual, clears, tube = template.check(wealth)
            terminal = template.terminal_accepts(wealth)
            assert not actual or terminal
            self.counts['lookups'] += 1
            self.counts['actual_cash_accepts'] += actual
            self.counts['all_feedback_accepts'] += clears
            self.counts['tube_accepts'] += tube
            self.counts['terminal_accepts'] += terminal
            if self.reuse and terminal:
                refunded = template.refund(wealth)
                assert min(refunded.values()) > 0 and sum(refunded.values()) <= sum(wealth.values())
                self.counts['reused_children'] += 1
                self.counts['market_calls_avoided'] += template.quote_count
                return template.returned_price, refunded
        self.recording = defaultdict(deque)
        start = len(self.finished)
        try:
            price, final = super().visit(path, wealth, stop, use_support)
            item = compile_template(wealth, final, price, self.recording, self.finished[start:])
            self.templates[path] = item
            self.counts['fresh_templates'] += 1
            return price, final
        except Restart:
            self.forget_epoch()
            raise
        finally:
            self.recording = None


def normalized_price(price):
    return tuple(v-price[0] for v in price)


def run_cold(side, reuse, memoize, whole_probe=False):
    market = ReplayMarket(side, reuse, whole_probe)
    cache = {}
    raw_reply = stage33.actual_reply

    def reply(chart, price):
        key = normalized_price(price)
        if memoize and key in cache:
            market.counts['projective_cache_hits'] += 1
            return cache[key]
        market.counts['chart_invocations'] += 1
        try:
            answer = raw_reply(chart, price)
        except Restart:
            cache.clear()
            market.forget_epoch()
            raise
        cache[key] = answer
        return answer

    with patch.object(stage33, 'actual_reply', reply):
        # Keep original side information out of the guard to retain the hard node.
        result = market.run(stop=True, use_support=False)
    root_history = market.finished[-1][1]
    certificate = original_certificate(side*pow2(50), result[0])
    return result, root_history, certificate, market.counts


def check_cold_reuse():
    results = {}
    for side in (-1, 1):
        plain = run_cold(side, False, False)
        reuse = run_cold(side, True, True)
        whole = run_cold(side, True, True, whole_probe=True)
        assert plain[:3] == reuse[:3]
        assert len(reuse[1]) == 5
        assert plain[3]['quotes'] == 25
        assert reuse[3]['quotes']+reuse[3]['market_calls_avoided'] == 25
        assert 0 < reuse[3]['reused_children'] <= 3
        assert reuse[3]['chart_invocations'] < plain[3]['chart_invocations']
        assert whole[0] == plain[0] and whole[2] == plain[2]
        assert len(whole[1]) == 3 and len({p.raw for p in whole[1]}) == 1
        assert whole[3]['physical_market_clears'] == 10
        assert whole[3]['reused_root_probes'] == whole[3]['reused_children'] == 2
        results[side] = {'root': reuse[0], 'certificate': reuse[2],
                         'baseline': dict(plain[3]), 'replay': dict(reuse[3]),
                         'whole_probe_replay': dict(whole[3]), 'whole_probe_charged_children': len(whole[1])}
    return results


def check_guard_boundaries():
    price, bid = (0,), ((0, 1),)
    menus = ((1, bid), (-1, bid))
    reference, target = (Q(1), Q(1)), (Q(5, 4), Q(3, 4))
    _, old_value = circulation_price([(h, w, b) for (h, b), w in
                                      zip(menus, reference, strict=True)], 1)
    assert old_value == 2
    actual = tuple(menu_gain(h, b, price, (1,))-FEE for h, b in menus)
    assert dot(actual, reference) < 0 < dot(actual, target)

    # The newly settled direction is fixed. It may cost less than zero even
    # when the opposite unexecuted direction would make the old price invalid.
    favorable = tuple(menu_gain(h, b, price, (-1,))-FEE for h, b in menus)
    assert dot(favorable, target) < 0

    # A two-round record has a valid terminal contract even if a virtual first
    # round would have required more cash. The second quote on the old wallet
    # is the unique exact minimizer.
    eta = Q(1, 16)
    first_factors = tuple(1+eta*g for g in actual)
    before_second = tuple(w*a for w, a in zip(reference, first_factors, strict=True))
    second, _ = circulation_price([(h, w, b) for (h, b), w in
                                    zip(menus, before_second, strict=True)], 1)
    assert second == (1,)
    second_factors = tuple(1+eta*(menu_gain(h, b, second, (-1,))-FEE) for h, b in menus)
    terminal = tuple(a*b for a, b in zip(first_factors, second_factors, strict=True))
    assert dot(first_factors, target) > sum(target)
    assert dot(terminal, target) < sum(target)

    # Boolean feedback is the actual cash interface. It does not characterize
    # optimality of the convex pricing objective in arbitrary real directions.
    trade = ((1, ((0, 1),)), (1, ((1, 0),)), (-1, ((1, 0),)))
    zero = (0, 0)
    assert all(sum(menu_gain(h, b, zero, v) for h, b in trade) <= 0
               for v in product((-1, 1), repeat=2))
    assert sum(menu_gain(h, b, zero, (1, 0)) for h, b in trade) == 1
    return {'market_value': str(old_value), 'bad_replay_gain': str(dot(actual, target)),
            'fixed_actual_feedback_gain': str(dot(favorable, target)),
            'virtual_first_overspend': str(dot(first_factors, target)-sum(target)),
            'actual_terminal_reserve': str(sum(target)-dot(terminal, target)),
            'boolean_cash_test_does_not_certify_optimality': True}


def components(rows, pivots):
    table = basis_tableau(rows, pivots)
    parts = list(range(len(rows[0])))
    for pivot, row in zip(pivots, table, strict=True):
        for j, a in enumerate(row):
            if a and parts[j] != parts[pivot]:
                old, new = parts[j], parts[pivot]
                parts = [new if x == old else x for x in parts]
    return tuple(parts)


def projective_key(price, blocks):
    first = {}
    return tuple(p-first.setdefault(group, p) for p, group in zip(price, blocks, strict=True))


def check_stabilizer():
    rows = ((Q(1), Q(0), Q(2), Q(0), Q(0)),
            (Q(0), Q(1), Q(0), Q(-3), Q(0)))
    pivots = (0, 1)
    groups = components(rows, pivots)
    assert groups[0] == groups[2] and groups[1] == groups[3]
    assert len(set(groups)) == 3
    original = basis_tableau(rows, pivots)
    same = tested = 0
    for shift in product((-1, 0, 1), repeat=5):
        scaled = tuple(tuple(a*pow2(-t) for a, t in zip(row, shift, strict=True)) for row in rows)
        equal = basis_tableau(scaled, pivots) == original
        assert equal == (projective_key(shift, groups) == (0,)*5)
        tested += 1
        same += equal

    # Equal rounded matrices may hide a nonzero exact stabilizer edge.
    hidden = ((Q(1), pow2(-80)),)
    chart = stage33.LayeredMotherChart(hidden, (0,))
    try:
        stage33.actual_reply(chart, (0, 0))
    except Restart:
        pass
    a = stage33.actual_reply(chart, (0, 0))
    b = stage33.actual_reply(chart, (1, 0))
    assert a == b
    assert projective_key((1, 0), components(hidden, (0,))) != (0, 0)
    return {'tested_exact_scalings': tested, 'preserved_raw_charts': same,
            'short_graphs_agree_outside_exact_stabilizer': a == b}


def annihilator(vectors, dimension):
    if not vectors:
        return tuple(tuple(Q(i == j) for j in range(dimension)) for i in range(dimension))
    pivots = independent_rows(tuple(zip(*vectors, strict=True)))
    chart = basis_tableau(vectors, pivots)
    result = []
    for slot in range(dimension):
        if slot not in pivots:
            row = [Q(j == slot) for j in range(dimension)]
            for i, pivot in enumerate(pivots):
                row[pivot] = -chart[i][slot]
            result.append(tuple(row))
    return tuple(result)


def nonnegative_lift(columns, generators, negative, vector):
    basis = tuple(columns[i] for i in generators)
    result = [Q(0)]*len(columns)
    if basis:
        positions = independent_rows(tuple(zip(*basis, strict=True)))
        coefficients = solve_square([[col[i] for col in basis] for i in positions],
                                    [vector[i] for i in positions])
        for i, coeff in zip(generators, coefficients, strict=True):
            if coeff >= 0:
                result[i] += coeff
            else:
                result = [x-coeff*y for x, y in zip(result, negative[i], strict=True)]
    assert min(result) >= 0 and tuple(dot(row, result) for row in zip(*columns, strict=True)) == vector
    return tuple(result)


def signed_rays(projected):
    rays = defaultdict(lambda: {-1: [], 1: []})
    for i, col in enumerate(projected):
        first = next((x for x in col if x), None)
        if first is not None:
            sign = 1 if first > 0 else -1
            rays[tuple(x/first for x in col)][sign].append((i, abs(first)))
    return rays


def reduce_columns(columns, target):
    """Recompute each quotient from the fixed raw columns and recorded opposite pairs."""
    forced, negatives = [], {}
    while True:
        projection = annihilator(tuple(columns[i] for i in forced), len(columns[0]))
        projected = tuple(tuple(dot(row, col) for row in projection) for col in columns)
        rays = signed_rays(projected)
        pair = next((names for names in rays.values() if names[-1] and names[1]), None)
        if pair is None:
            break
        (i, a), (j, b) = pair[1][0], pair[-1][0]
        ratio = b/a
        residual = tuple(-ratio*x-y for x, y in zip(columns[i], columns[j], strict=True))
        lift = list(nonnegative_lift(columns, forced, negatives, residual))
        lift[j] += 1
        negatives[i] = tuple(x/ratio for x in lift)
        assert tuple(dot(row, negatives[i]) for row in zip(*columns, strict=True)) == tuple(
            -x for x in columns[i])
        forced.append(i)

    representatives = []
    for same_line in rays.values():
        names = [i for entries in same_line.values() for i, _ in entries]
        representatives.append(target if target in names else names[0])
    if representatives:
        representatives.sort(key=lambda i: (i != target, i))
        faces = [projected[i] for i in representatives]
        basis = independent_rows(faces)
        exact = basis_tableau(tuple(zip(*faces, strict=True)), basis)
        ids = set(basis)
        representatives = [i for j, i in enumerate(representatives)
                           if j in ids or any(row[j] < 0 for row in exact)]
    return tuple(representatives), projection, tuple(forced), negatives


def check_exact_conic_reduction():
    first = tuple(tuple(map(Q, col)) for col in (
        (1, 0), (0, 1), (1, -1), (-1, 1), (1, 1), (2, 2), (2, 0)))
    assert stage33.fundamental_sides(tuple(zip(*first)), (0, 1)) == (0,)*len(first)
    remaining, project, forced, _ = reduce_columns(first, 0)
    assert remaining == (0,) and len(forced) == 1
    primal = tuple(dot(project[0], col) for col in first)
    assert min(primal) >= 0 and primal[0] > 0

    cascade = tuple(tuple(map(Q, col)) for col in (
        (1, 0, 0), (-1, 0, 0), (0, 1, 0), (1, -1, 0), (0, 0, 1), (0, 1, -1)))
    assert sum(bool(s[-1] and s[1]) for s in signed_rays(cascade).values()) == 1
    remain, _, forced, negatives = reduce_columns(cascade, 4)
    assert not remain and len(forced) == 3
    for i, col in enumerate(cascade):
        y = list(nonnegative_lift(cascade, forced, negatives, tuple(-x for x in col)))
        y[i] += 1
        assert y[i] > 0 and all(dot(row, y) == 0 for row in zip(*cascade))

    needs_lift = tuple(tuple(map(Q, col)) for col in (
        (1, 0, 0), (-1, 0, 0), (2, 1, 0), (3, 0, 1), (5, -1, -1)))
    remain, _, forced, negatives = reduce_columns(needs_lift, 2)
    assert set(remain) == {2, 3, 4}
    y = list(nonnegative_lift(needs_lift, forced, negatives, (Q(-10), Q(0), Q(0))))
    for i in remain:
        y[i] += 1
    assert y == [0, 10, 1, 1, 1] and all(dot(row, y) == 0 for row in zip(*needs_lift))

    irredundant = tuple((Q(1), Q(i), Q(i*i)) for i in range(-3, 4))
    unchanged, _, _, _ = reduce_columns(irredundant, 0)
    assert len(unchanged) == len(irredundant)
    cap = Q(39, 40)
    base_rates = {'mixed': Q('42.173011001'), 'market_bits': Q('42.224235988')}
    ceiling = {k: Q(ceil(a*cap*10**9), 10**9) for k, a in base_rates.items()}
    assert all(base_rates[k]-ceiling[k] > 1 for k in base_rates)
    return {'previously_unknown_columns': len(first), 'kept_after_exact_reduction': len(remaining),
            'cascade_rank_drops': len(cascade)//2, 'verified_negative_lifts': len(cascade)+1,
            'convex_position_columns_kept': len(unchanged),
            'conditional_clock_at_39_over_40': {k: decimal9(a) for k, a in ceiling.items()}}


if __name__ == '__main__':
    print(json.dumps({'hard_worlds': check_cold_reuse(), 'boundary': check_guard_boundaries(),
                      'stabilizer': check_stabilizer(), 'conic_reduction': check_exact_conic_reduction()},
                     sort_keys=True))
