"""Exact cold LP experiments with funded fresh priors and projected pools."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import median, menu_gain
from research.stage23.funded import MenuGroup
from research.stage23.packets import ScalarTree, signature
from research.stage24.cold import ray


REFUND_DENOMINATOR = 1 << 96


class SingleSlotGroup(MenuGroup):
    def __init__(self, side, slots, pivot, prior):
        self.side, self.slots, self.description = side, slots, pivot
        self.cuts = [[]]
        self.funds = {(v,): w for v, w in prior.items()}
        offsets = (1, 2) if pivot is not None else (0,)
        self.physical = sorted({(guess - offset,) for guess, offset in product((1, 2), offsets)})
        self.reference = {v: self.funds[v] for v in self.physical}

    def cut_for_price(self, p, offset, tree):
        threshold = self.side * p[self.slots[0]] - offset
        tree.insert(threshold)
        return self.refine([[threshold]])


def mass(group):
    return sum(group.funds.values(), F(0))


def down_refund(value):
    return F(value.numerator * REFUND_DENOMINATOR // value.denominator, REFUND_DENOMINATOR)


def leaf_containing(leaves, value):
    return next((a, b) for a, b in leaves if a <= value <= b)


def true_profile(group, demands):
    offset = demands[group.description[1]] if group.description is not None else 0
    slots = tuple(demands[i] for i in group.slots)
    return tuple(a - offset for a in slots) + ((slots[0] - slots[1],) if len(slots) == 2 else ())


def fresh_budget(groups, leaves_in, tree, prior, budgets, true_side, demands, counts, scope):
    """Compare the terminal dyadic box's full cash to its closed-form mass."""
    lower_bounds = {}
    for key, group in groups.items():
        if group.side != true_side:
            continue
        profile = true_profile(group, demands)
        assert profile in group.physical
        old = [leaf_containing(leaves_in, x) for x in profile]
        last = [leaf_containing(tree.leaves, x) for x in profile]
        delta = 0
        for (a, b), (l, u) in zip(old, last, strict=True):
            assert a <= l <= u <= b
            big, small = b - a + 1, u - l + 1
            assert big & (big - 1) == small & (small - 1) == 0
            delta += big.bit_length() - small.bit_length()

        budget = budgets[key]
        multiplier = group.reference[profile] / (budget * prod(prior[x] for x in profile))
        bound = F(1, len(leaves_in)**len(profile) * (1 << delta)) * multiplier
        whole_box = tuple(product(*(range(l, u + 1) for l, u in last)))
        assert all(p in group.funds for p in whole_box)
        box_cash = sum(group.funds[p] for p in whole_box)
        assert budget * bound == box_cash <= mass(group)
        lower_bounds[key] = bound
        counts[f'{scope}_true_box_checks'] += 1
        counts[f'{scope}_nonempty_refinements'] += delta > 0
        counts[f'{scope}_dyadic_depth_spent'] += delta
    return lower_bounds


def run(sign, *, lower_arity=False, quantiles=3, child_quantiles=None, scalar_bits=3, child_fan=3,
        tie_values=(1, 0, -1), record=True):
    """Use a fixed tie preference in each attempt, subject to exact optimality."""
    oracle = ray(sign, 1, 1)
    (h, logs), = oracle.circuit_demands
    assert h == sign
    demands = tuple(logs[i] + 1 - min(logs.values()) for i in range(2))
    tree, counts = ScalarTree(scalar_bits), Counter()
    depth, invest, eta, fee = 3, F(1, 8), F(1, 8), F(1, 2**61)
    proof_fee = 2 * fee
    grid = F(1, REFUND_DENOMINATOR)
    assert invest * grid < (1 - invest) * eta * (proof_fee - fee)
    events = []

    def block(arity, budgets):
        prior, leaves = tree.snapshot(), tuple(tree.leaves)
        build = MenuGroup if arity == 2 else SingleSlotGroup
        groups = {key: build(*key, prior) for key in budgets}
        for key, group in groups.items():
            amount = budgets[key]
            group.funds = {v: amount * wealth for v, wealth in group.funds.items()}
            group.reference = {v: amount * wealth for v, wealth in group.reference.items()}
            assert mass(group) == amount
        counts['fresh_blocks'] += 1
        return groups, prior, leaves

    def choose(aggregate, tie):
        quotes = [(h, w, menu) for (h, menu), w in sorted(aggregate.items())]
        price, optimum = circulation_price(quotes, 2)
        preferred = (tie, tie)
        energy = sum(w * max(0, *(b - h * preferred[i] for i, b in menu))
                     for h, w, menu in quotes)
        if energy == optimum:
            counts['preferred_optima'] += 1
            return preferred
        return price

    def pooled_return(groups, child_path, tie):
        sent = {key: mass(g) for key, g in groups.items()}
        projection = {key: (key[0], key[1][:1], key[2]) if lower_arity else key for key in groups}
        budgets = Counter()
        for key, amount in sent.items():
            budgets[projection[key]] += amount
        assert all(amount > 0 for amount in budgets.values())
        children, prior, leaves = block(1 if lower_arity else 2, budgets)
        price = visit(children, child_path, child_fan, tie)
        bound = fresh_budget(children, leaves, tree, prior, budgets, sign, demands, counts, 'child')
        returned = {key: mass(g) for key, g in children.items()}
        ideal_factors = {key: returned[key] / budget for key, budget in budgets.items()}
        stored_factors = {key: down_refund(factor) for key, factor in ideal_factors.items()}
        ideal_paid, actual_paid = Counter(), Counter()
        assert sum(returned.values()) <= sum(sent.values())
        for key, g in groups.items():
            child = projection[key]
            exact, stored = ideal_factors[child], stored_factors[child]
            if g.side == sign:
                assert exact >= bound[child]
                v = true_profile(g, demands)
                expected = v[:1] if lower_arity else v
                assert expected == true_profile(children[child], demands)
            g.funds = {v: stored * w for v, w in g.funds.items()}
            g.reference = {v: stored * w for v, w in g.reference.items()}
            part = mass(g)
            ideal = sent[key] * exact
            assert part == sent[key] * stored <= ideal
            ideal_paid[child] += ideal
            actual_paid[child] += part
            counts['cross_group_transfers'] += 1
            counts['cross_group_changed'] += part != sent[key]
            counts['cross_group_gain'] += part > sent[key]
            counts['cross_group_loss'] += part < sent[key]
        assert returned == ideal_paid
        profitable = []
        for key, ideal in returned.items():
            assert 0 <= ideal - actual_paid[key] < budgets[key] * grid
            assert 0 <= ideal_factors[key] - stored_factors[key] < grid
            counts['strict_refund_roundings'] += actual_paid[key] < ideal
            if actual_paid[key] > budgets[key]:
                assert ideal > budgets[key]
                profitable.append({'description': key, 'input': budgets[key],
                                   'returned_before_rounding': ideal, 'paid': actual_paid[key]})
        counts['profitable_child_groups'] += len(profitable)
        assert sum(actual_paid.values()) <= sum(returned.values()) <= sum(sent.values())
        counts['pooled_edges'] += 1
        counts['projected_groups'] += len(groups) - len(children)
        if record:
            events.append({'pooled_path': child_path, 'input': sum(sent.values()),
                           'returned_before_rounding': sum(returned.values()),
                           'paid': sum(actual_paid.values()), 'entry_leaves': len(leaves),
                           'exit_leaves': len(tree.leaves), 'profitable_child_groups': profitable})
        return price, {key: ideal_factors[projection[key]] for key in groups}

    def visit(groups, path, fan, tie):
        results = []
        bands = child_quantiles if path and child_quantiles is not None else quantiles
        for _ in range(fan):
            entry = sum(mass(g) for g in groups.values())
            offsets = {key: g.active_offset(path) for key, g in groups.items()}
            aggregate = Counter()
            for key, g in groups.items():
                off = offsets[key]
                if off is not None:
                    for v, w in g.quote_grid(bands, tree):
                        aggregate[g.side, g.menu(v, off)] += w
            price = choose(aggregate, tie)
            parked = {}
            for key, g in groups.items():
                off, menus = offsets[key], None
                if off is not None:
                    cells = g.cut_for_price(price, off, tree)
                    menus = {v: g.menu(cells[signature(v, g.cuts)], off) for v in g.funds}
                parked[key] = (g.funds.copy(), g.reference.copy(), menus)
                g.funds = {v: invest * w for v, w in g.funds.items()}
                g.reference = {v: invest * w for v, w in g.reference.items()}
            funded = sum(mass(g) for g in groups.values())

            next_path = (*path, price)
            ideal = None
            if len(next_path) == depth:
                result = median(next_path)
            elif len(next_path) == 1:
                result, ideal = pooled_return(groups, next_path, tie)
            else:
                result = visit(groups, next_path, 1, tie)
                counts['same_block_returns'] += 1
            assert sum(mass(g) for g in groups.values()) <= funded

            labels = oracle.quote(result).labels
            feedback = tuple((x > y) - (x < y) if x != y else z
                             for x, y, z in zip(result, price, labels, strict=True))
            for key, g in groups.items():
                cash, reference, menus = parked[key]
                off = offsets[key]
                for v in g.funds:
                    gain = menu_gain(g.side, menus[v], price, feedback) if menus is not None else 0
                    g.funds[v] += (1 - invest) * cash[v] * (1 + eta * (gain - fee))
                for v in g.reference:
                    gain = menu_gain(g.side, g.menu(v, off), price, feedback) if menus is not None else 0
                    g.reference[v] += (1 - invest) * reference[v] * (1 + eta * (gain - fee))
                    assert g.funds[v] == g.reference[v]
                    if ideal is not None:
                        proof = (1 - invest) * (1 + eta * (gain - proof_fee)) + invest * ideal[key]
                        upper = (1 - invest) * (1 + eta * (gain - fee)) + invest * ideal[key]
                        assert reference[v] * proof <= g.reference[v] <= reference[v] * upper
                        counts['pointwise_fee_slack_checks'] += 1
                    counts['physical_balances_checked'] += 1
            assert sum(mass(g) for g in groups.values()) <= entry
            counts['real_quotes'] += 1
            if record:
                events.append({'path': path, 'proposal': price, 'returned_price': result,
                               'actual_labels': labels})
            results.append(result)
        return median(results)

    descriptions = (None, *product(range(depth), range(2)))
    roots = []
    for tie in tie_values:
        budgets = dict.fromkeys(product((-1, 1), product(range(2), repeat=2), descriptions), F(1))
        groups, prior, leaves = block(2, budgets)
        output = visit(groups, (), 1, tie)
        fresh_budget(groups, leaves, tree, prior, budgets, sign, demands, counts, 'root')
        roots.append(output)
    assert counts['pooled_edges'] == len(tie_values)
    assert counts['same_block_returns'] == len(tie_values) * child_fan
    assert counts['real_quotes'] == len(tie_values) * (1 + 2 * child_fan)
    return {'slope_sign': sign, 'pooled_projection': lower_arity, 'roots': roots,
            'signed_target_returns': [sign * p[0] for p in roots], 'events': events, **counts}


def checks():
    assert down_refund(F(1, 2**97)) == 0
    assert down_refund(F(3, 2**97)) == F(1, 2**96)
    full = run(-1)
    reduced = run(1, lower_arity=True, scalar_bits=4, quantiles=2, child_quantiles=32)
    for case in (full, reduced):
        assert case['roots'] == [(1, 1), (0, 0), (-1, -1)]
        assert set(case['signed_target_returns']) == {-1, 0, 1}
        assert case['root_nonempty_refinements'] > 0 and case['cross_group_changed'] > 0
        assert case['strict_refund_roundings'] > 0 and case['pointwise_fee_slack_checks'] > 0
    assert reduced['child_nonempty_refinements'] > 0 and reduced['projected_groups'] > 0
    profitable = run(1, lower_arity=True, child_fan=17, tie_values=(0,))
    assert profitable['profitable_child_groups'] == 2
    assert profitable['cross_group_gain'] == 4 and profitable['cross_group_loss'] == 52
    return [full, reduced, profitable]


if __name__ == '__main__':
    print(json.dumps(checks(), default=str, sort_keys=True))
