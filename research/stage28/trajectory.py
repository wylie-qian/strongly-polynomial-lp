"""Replay distance-dependent funding on two exact, cold LP markets."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
import json
from math import lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.full_market import median, menu_gain, weighted_leaf
from research.stage23.packets import ScalarTree, signature
from research.stage24.pooled import MenuGroup, SingleSlotGroup, fresh_budget, mass, true_profile
from research.stage25.charge import FEE
from research.stage25.market import market_energy, scaled_price
from research.stage27.decoder import ModularMotherChart, check_chart, exact_labels, pow2
from research.stage27.market import round_down
from research.stage27.trajectory import CommonQuantiles
from research.stage28.cash import original_certificate
from research.stage28.tree import TREES


PRECISION = 96
TAU = Q(1, 2**70)
FEE_PAID = FEE / 2


def short_sum(values):
    result = Q(0)
    for value in values:
        result = round_down(result + round_down(value, PRECISION), PRECISION)
    return result


def relative_refund(amount, returned, short_amount, short_returned):
    assert 0 < (1 - TAU) * amount <= short_amount <= amount
    assert (1 - TAU) * returned <= short_returned <= returned
    ratio = round_down((1 - TAU) * short_returned / short_amount, PRECISION)
    ideal = returned / amount
    assert (1 - TAU)**3 * ideal <= ratio <= ideal
    return ratio


def distance(pivot, level):
    return 0 if pivot is None else max(0, pivot[0] - level + 1)


class Market:
    def __init__(self, rhs, fans):
        self.rhs, self.fans = rhs, fans
        self.depth, self.cut = len(fans), 2
        self.params = (TREES[6],) * self.cut + (TREES[4],) * (self.depth - self.cut)
        self.boosts = tuple(p.boost_root**2 for p in self.params)
        self.geometry = ScalarTree(3)
        self.chart = ModularMotherChart(((Q(1), Q(rhs)),), (0,))
        assert not self.chart.learned
        self.joint = CommonQuantiles()
        self.counts = self.joint.counts
        self.history = []
        self.prices = set()
        self.checked_distances = defaultdict(set)

    def block(self, budgets, slots):
        prior, leaves = self.geometry.snapshot(), tuple(self.geometry.leaves)
        base = MenuGroup if slots == 2 else SingleSlotGroup
        group_class = self.joint.group_class(base)
        groups = {key: group_class(*key, prior) for key in budgets}
        for key, group in groups.items():
            group.funds = {v: w * budgets[key] for v, w in group.funds.items()}
            group.reference = {v: w * budgets[key] for v, w in group.reference.items()}
            assert mass(group) == budgets[key] > 0
        self.counts['fresh_blocks'] += 1
        return groups, prior, leaves

    def offer(self, groups, path):
        offsets = {key: g.active_offset(path) for key, g in groups.items()}
        merged = Counter()
        # The parked fraction is common to all priced groups in this block.
        for key, group in groups.items():
            off = offsets[key]
            if off is not None:
                for v, w in group.quote_grid(256, self.geometry):
                    merged[group.side, group.menu(v, off)] += w
        assert not self.joint.active and not self.joint.prepared
        denominator = lcm(*(w.denominator for w in merged.values()))
        quotes = [(h, int(w * denominator), menu) for (h, menu), w in merged.items()]
        _, optimum, _ = scaled_price(quotes, 2, audit=True)
        bound = max(abs(b) for _, _, menu in quotes for _, b in menu)
        value, _, price = min((market_energy(quotes, v), sum(map(abs, v)), v)
                              for v in product(range(-bound, bound + 1), repeat=2))
        assert optimum == value
        for feedback in product((-1, 1), repeat=2):
            assert sum(w * menu_gain(h, m, price, feedback) for h, w, m in quotes) <= 0
            self.counts['clearing_checks'] += 1
        if not self.prices:
            assert not self.history and price == (0, 0)
        self.prices.add(price)
        self.counts['cleared_quotes'] += 1
        return price, offsets

    def feedback(self, proposal, returned):
        reply = self.chart.reply(returned)
        check_chart(self.chart, reply, [pow2(-v) for v in returned])
        labels = exact_labels(reply[0], reply[2], self.chart.eps)
        scores = tuple(1 - self.rhs * x for x in returned)
        assert all(z == self.rhs for x, z in zip(scores, labels, strict=True) if x == max(scores))
        self.history.append((returned, labels))
        return tuple((x > y) - (x < y) if x != y else z
                     for x, y, z in zip(returned, proposal, labels, strict=True))

    def leaf(self, path):
        output = weighted_leaf(path, self.boosts)
        # Track the true circuit through every legal threshold on this path.
        weights, thresholds, growth = (Q(1, 2), Q(1, 2)), {0}, Q(1)
        for price, p, boost in zip(path, self.params, self.boosts, strict=True):
            scores = tuple(1 - self.rhs * x for x in price)
            order = sorted(range(2), key=lambda i: (-scores[i], i))
            remaining, raised = p.delta, [Q(0), Q(0)]
            for i in order:
                raised[i] = min(remaining, weights[i])
                remaining -= raised[i]
            assert remaining == 0
            legal = {scores[i] for i in order if raised[i] > 0}
            next_thresholds = set()
            for t in thresholds:
                violations = sum(weights[i] for i in order if scores[i] > t)
                choices = {t} if violations <= p.delta else set()
                if violations >= p.delta:
                    choices.update(legal)
                for new_t in choices:
                    assert new_t >= t
                    assert all(raised[i] == weights[i] for i in order if scores[i] > new_t)
                next_thresholds.update(choices)
            normalizer = 1 + (boost - 1) * p.delta
            weights = tuple((w + (boost - 1) * b) / normalizer
                            for w, b in zip(weights, raised, strict=True))
            assert sum(weights) == 1
            thresholds = next_thresholds
            growth *= p.boost_root / normalizer
        assert growth > 4
        assert all(1 - self.rhs * x <= t for t in thresholds for x in output)
        self.counts['global_leaves'] += 1
        self.counts['legal_leaf_thresholds'] += len(thresholds)
        return output

    def cross(self, groups, path):
        projection = {key: (key[0], key[1][:1], key[2]) for key in groups}
        sent = {key: mass(g) for key, g in groups.items()}
        budgets, parts = Counter(), defaultdict(list)
        for key, group in groups.items():
            u = projection[key]
            budgets[u] += sent[key]
            parts[u].append(short_sum(group.funds.values()))
        self.counts['projected_groups'] += len(groups) - len(budgets)
        children, prior, leaves = self.block(budgets, 1)
        returned = self.visit(children, path)
        true_demands = (1, 1)
        true_bounds = fresh_budget(children, leaves, self.geometry, prior, budgets,
                                   self.rhs, true_demands, self.counts, 'child')
        end = {key: mass(g) for key, g in children.items()}
        assert sum(end.values()) <= sum(budgets.values())
        stored = {key: relative_refund(amount, end[key], short_sum(parts[key]),
                                       short_sum(children[key].funds.values()))
                  for key, amount in budgets.items()}
        paid, ideal_paid = Counter(), Counter()
        for key, group in groups.items():
            u = projection[key]
            if group.side == self.rhs:
                assert true_profile(group, true_demands)[:1] == true_profile(children[u], true_demands)
                assert stored[u] >= (1 - TAU)**3 * true_bounds[u]
            group.funds = {v: w * stored[u] for v, w in group.funds.items()}
            updated = {}
            for v, w in group.reference.items():
                ideal = end[u] * (w / budgets[u])
                updated[v] = ideal * (stored[u] * budgets[u] / end[u])
                assert (1 - TAU)**3 * ideal <= updated[v] == group.funds[v] <= ideal
                self.counts['pointwise_cross_refunds'] += 1
            group.reference = updated
            part = mass(group)
            assert part == sent[key] * stored[u]
            ideal_paid[u] += end[u] * (sent[key] / budgets[u])
            paid[u] += part
        assert ideal_paid == end
        for key, z in end.items():
            assert 0 < (1 - TAU)**3 * z <= paid[key] <= z
            self.counts['strict_refund_roundings'] += paid[key] < z
            self.counts['profitable_child_groups'] += paid[key] > budgets[key]
        self.counts['cross_edges'] += 1
        return returned

    def visit(self, groups, path):
        level = len(path)
        p, fan = self.params[level], self.fans[level]
        at_cut, terminal = level + 1 == self.cut, level + 1 == self.depth
        results = []
        reference_entry = {key: g.reference.copy() for key, g in groups.items()}
        for _ in range(fan):
            opening = sum(map(mass, groups.values()))
            price, offsets = self.offer(groups, path)
            parked = {}
            for key, group in groups.items():
                d, off = distance(key[2], level), offsets[key]
                assert (d == 0) == (off is not None)
                menus = None
                if off is not None:
                    reps = group.cut_for_price(price, off, self.geometry)
                    menus = {v: group.menu(reps[signature(v, group.cuts)], off) for v in group.funds}
                c = p.investment(d)
                retained = p.base(d) if at_cut and d else 1 - c
                sent = c * (1 - p.floor(d - 1)) if at_cut and d else c
                assert 0 < sent <= 1 and retained + sent == 1
                before = group.reference.copy()
                parked[key] = ({v: retained * w for v, w in group.funds.items()}, before, menus)
                group.funds = {v: sent * w for v, w in group.funds.items()}
                group.reference = {v: w - retained * w for v, w in before.items()}
                assert all(0 < w == group.funds[v] for v, w in group.reference.items())
                kind = 'cross' if at_cut else 'leaf' if terminal else 'ordinary'
                self.checked_distances[kind].add(d)
                if d >= 2 and c == 1:
                    self.counts['full_investment_groups'] += sent == 1
                    self.counts['retained_full_investment_groups'] += at_cut and retained > 0

            funded = sum(map(mass, groups.values()))
            next_path = (*path, price)
            if terminal:
                returned = self.leaf(next_path)
                assert sum(map(mass, groups.values())) == funded
            elif at_cut:
                returned = self.cross(groups, next_path)
            else:
                returned = self.visit(groups, next_path)
                self.counts['ordinary_edges'] += 1
            assert sum(map(mass, groups.values())) <= funded
            feedback = self.feedback(price, returned)

            for key, group in groups.items():
                cash, before, menus = parked[key]
                d, off = distance(key[2], level), offsets[key]
                for v in group.funds:
                    factor = 1
                    if d == 0:
                        gain = menu_gain(group.side, menus[v], price, feedback)
                        factor += p.eta * (gain - FEE_PAID)
                    group.funds[v] += cash[v] * factor
                for v, initial in before.items():
                    c = p.investment(d)
                    refund = group.reference[v]
                    if d:
                        base = p.base(d)
                        guarantee = c * p.floor(d - 1)
                        excess = refund if at_cut else refund - initial * guarantee
                        assert excess >= 0
                        expected = initial * base + excess
                        self.counts['dormant_balance_checks'] += 1
                    else:
                        gain = menu_gain(group.side, group.menu(v, off), price, feedback)
                        expected = initial * (1 - c) * (1 + p.eta * (gain - FEE_PAID)) + refund
                    assert 0 < group.funds[v] == expected
                    group.reference[v] = expected
                    self.counts['physical_balances_checked'] += 1
            assert sum(map(mass, groups.values())) <= opening
            self.counts['cash_conservation_checks'] += 1
            results.append(returned)
        if level not in (0, self.cut):
            assert fan <= p.fanout
            for key, group in groups.items():
                d = distance(key[2], level)
                if d:
                    assert all(w >= p.floor(d) * reference_entry[key][v]
                               for v, w in group.reference.items())
                    self.counts['ordinary_dormant_floor_checks'] += len(group.reference)
        return median(results)

    def run(self):
        descriptions = (None, *product(range(self.depth), range(2)))
        budgets = dict.fromkeys(product((-1, 1), product(range(2), repeat=2), descriptions), Q(1))
        groups, prior, leaves = self.block(budgets, 2)
        root = self.visit(groups, ())
        fresh_budget(groups, leaves, self.geometry, prior, budgets, self.rhs, (1, 1),
                     self.counts, 'root')
        assert len(self.history) == self.counts['cleared_quotes']
        assert self.checked_distances['leaf'] == {0, 1}
        assert self.checked_distances['ordinary'] == set(range(self.depth + 1))
        assert self.checked_distances['cross'] == set(range(self.depth))
        assert self.counts['strict_refund_roundings']
        assert self.counts['full_investment_groups'] and self.counts['retained_full_investment_groups']
        assert self.prices == {(0, 0), (self.rhs, self.rhs)}
        return {'rhs': self.rhs, 'fanout': self.fans, 'root': root, 'distinct_prices': len(self.prices),
                'original_certificate': original_certificate(self.rhs, root[0]),
                'distances': {k: sorted(v) for k, v in self.checked_distances.items()},
                **dict(self.counts)}


def check_production_floors():
    """Certify all distinct recurrences using Bernoulli or a direct log bound."""
    cases = 0
    for p in TREES.values():
        for d in range(1, p.horizon + 2):
            loss = p.investment(d) * (1 - p.floor(d - 1))
            floor = p.floor(d)
            assert 0 < floor < 1 and 0 < loss < 1
            if d < p.horizon:
                assert floor == 1 - p.fanout * loss
            else:
                t = (1 - floor) / (1 + floor)
                negative_log_lower = 2 * sum(t**(2*j + 1) / (2*j + 1) for j in range(32))
                assert p.fanout * loss / (1 - loss) < negative_log_lower
            cases += 1
    return cases


def check_short_refunds():
    """Probe extreme positive magnitudes and zero using the same refund rule."""
    cases = 0
    for params in TREES.values():
        for d in range(1, params.horizon + 2):
            locked = params.base(d)
            sent = params.investment(d) * (1 - params.floor(d - 1))
            assert locked + sent == 1 and locked > 0 and sent > 0
            for magnitude, rate in product((Q(1, 2**1500), Q(1), Q(2**900)),
                                           (Q(0), Q(1, 2**900), Q(4, 7), Q(2**700))):
                amount = sent * magnitude
                end = amount * rate
                actual = relative_refund(amount, end, short_sum([amount]), short_sum([end]))
                assert bool(actual) == bool(end)
                assert locked * magnitude <= locked * magnitude + actual * amount
                assert actual * amount <= end
                cases += 1
    return cases


def check_weighted_leaf():
    path = ((2, -2), (2, -2), (2, -2), (-2, 2), (-2, 2), (-2, 2))
    boosts = (TREES[6].boost_root**2,) * 2 + (TREES[4].boost_root**2,) * 4
    full, suffix = weighted_leaf(path, boosts), weighted_leaf(path[2:], boosts[2:])
    assert full == (2, -2) and suffix == (-2, 2)
    return {'full_path': full, 'last_block': suffix}


def checks():
    runs = [Market(side, (3, 1, 3, 1, 1, 1)).run() for side in (-1, 1)]
    assert [run['original_certificate'] for run in runs] == ['infeasible', 'feasible']
    return {'production_floor_checks': check_production_floors(),
            'extreme_refund_checks': check_short_refunds(),
            'weighted_leaf_control': check_weighted_leaf(), 'cold_LP_runs': runs}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
