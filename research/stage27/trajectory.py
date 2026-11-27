"""Drive a small empty-history market with the common quantiles and modular LP replies."""

from collections import Counter, defaultdict
from contextlib import ExitStack
from fractions import Fraction as F
from itertools import product
import json
from math import lcm
from pathlib import Path
import sys
from types import SimpleNamespace
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.full_market import menu_gain
from research.stage23.packets import quantiles, signature
from research.stage24 import pooled
from research.stage25.market import scaled_price
from research.stage27.decoder import ModularMotherChart, check_chart, exact_labels, pow2


def directions(group):
    axes = [('exit', group.side, i) for i in group.slots]
    if len(group.slots) == 2:
        axes.append(('difference', group.side, *group.slots))
    return axes


class CommonQuantiles:
    """Collect simultaneous active groups before the market requests its first menu."""

    def __init__(self):
        self.active = []
        self.prepared = {}
        self.counts = Counter()

    def prepare(self, buckets, tree):
        marginals = defaultdict(Counter)
        for group, offset in self.active:
            for axis, direction in enumerate(directions(group)):
                shift = offset if direction[0] == 'exit' else 0
                for value, cash in group.funds.items():
                    marginals[direction][value[axis]+shift] += cash
        cuts = {d: quantiles(margin, buckets) for d, margin in marginals.items()}
        representatives, amounts, contributors = {}, Counter(), defaultdict(set)
        for group, offset in self.active:
            local = [[v-(offset if d[0] == 'exit' else 0) for v in cuts[d]]
                     for d in directions(group)]
            for axis in local:
                for value in axis:
                    tree.insert(value)
            group.refine(local)
            self.prepared[group] = []
            # Preserve the full mass of each surviving fine box, including its
            # virtual profiles. An actual profile supplies the pooled quote.
            for v in group.physical:
                key = group.side, group.slots, signature(v, local)
                representatives.setdefault(key, (group, v))
            for v, amount in group.funds.items():
                key = group.side, group.slots, signature(v, local)
                amounts[key] += amount
                contributors[key].add(group.description)
        for key, amount in amounts.items():
            group, physical = representatives[key]
            self.prepared[group].append((physical, amount))
            self.counts['cross_pivot_representatives'] += len(contributors[key]) > 1
        self.counts['groupwise_signatures'] += sum(map(len, contributors.values()))
        self.counts['joint_signatures'] += len(amounts)
        self.active.clear()

    def group_class(self, original):
        joint = self

        class Group(original):
            def active_offset(self, path):
                off = super().active_offset(path)
                if off is not None:
                    joint.active.append((self, off))
                return off

            def quote_grid(self, buckets, tree):
                if not joint.prepared:
                    joint.prepare(buckets, tree)
                return joint.prepared.pop(self)

        return Group


def check_case(sign, *, buckets, **options):
    joint = CommonQuantiles()
    counts = joint.counts
    base_ray = pooled.ray
    history = []

    def cold_ray(side, power, width):
        geometry = base_ray(side, power, width)
        row = ((1, side*F(1, 2**power)),)
        chart = ModularMotherChart(row, (0,))
        assert not chart.learned and not history

        def quote(price):
            answer = chart.reply(price)
            check_chart(chart, answer, [pow2(-v) for v in price])
            labels = exact_labels(answer[0], answer[2], chart.eps)
            for h, demand in geometry.circuit_demands:
                scores = {i: v-h*price[i] for i, v in demand.items()}
                assert all(labels[i] == h for i in scores if scores[i] == max(scores.values()))
            history.append((tuple(price), labels))
            return SimpleNamespace(labels=labels)

        return SimpleNamespace(circuit_demands=geometry.circuit_demands, quote=quote)

    def clearing(menus, goods):
        denominator = lcm(*(w.denominator for _, w, _ in menus))
        scaled = [(h, int(w*denominator), m) for h, w, m in menus]
        price, optimum, _ = scaled_price(scaled, goods, audit=True)
        for feedback in product((-1, 1), repeat=goods):
            assert sum(w*menu_gain(h, m, price, feedback) for h, w, m in menus) <= 0
            counts['feedback_checks'] += 1
        counts['markets'] += 1
        return price, F(optimum, denominator)

    with ExitStack() as scope:
        for name in ('MenuGroup', 'SingleSlotGroup'):
            scope.enter_context(patch.object(pooled, name, joint.group_class(getattr(pooled, name))))
        scope.enter_context(patch.object(pooled, 'circulation_price', clearing))
        scope.enter_context(patch.object(pooled, 'ray', cold_ray))
        result = pooled.run(sign, quantiles=buckets, record=False, **options)
    assert not joint.active and not joint.prepared
    assert result['real_quotes'] == counts['markets'] == len(history)
    assert counts['cross_pivot_representatives'] and result['cross_group_changed']
    assert counts['groupwise_signatures'] > counts['joint_signatures']
    return {**counts, 'side': sign, 'successful_quotes': len(history),
            'distinct_price_and_label_pairs': len(set(history)), 'returned_roots': result['roots'],
            'physical_cash_checks': result['physical_balances_checked'],
            'cross_group_refunds': result['cross_group_transfers']}


if __name__ == '__main__':
    print(json.dumps([check_case(-1, buckets=3, scalar_bits=3),
                      check_case(1, buckets=3, child_quantiles=16, lower_arity=True),
                      check_case(1, buckets=2, lower_arity=True, child_fan=5, tie_values=(0,))],
                     sort_keys=True))
