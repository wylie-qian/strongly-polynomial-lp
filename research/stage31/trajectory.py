"""Use ranked utility ties in actual payments along two cold-start LP price trees."""

from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import menu_gain
from research.stage29 import pay
from research.stage31.rates import funded_tree
from research.stage31.decoder import LayeredMotherChart
from research.stage31.market import batch_rank


def run_tree(side, tree):
    winners, counts = {}, Counter()

    def clear(menus, goods):
        proposed, energy = circulation_price(menus, goods)
        limit = max(abs(b) for _, _, menu in menus for _, b in menu)
        price = tuple(max(-limit, min(limit, p)) for p in proposed)
        values = {value for _, _, menu in menus for _, value in menu}
        atoms = tuple(sorted(values.union(price)))
        assert all(Fraction(value).denominator == 1 for value in atoms)
        index = {value: i for i, value in enumerate(atoms)}
        forms, menus_and_keys = {(): 0}, []
        for h, _, menu in menus:
            keys = []
            for i, intercept in menu:
                coefs = Counter({index[intercept]: 1})
                coefs[index[price[i]]] -= h
                row = tuple(sorted((j, c) for j, c in coefs.items() if c))
                keys.append(forms.setdefault(row, len(forms)))
            menus_and_keys.append((h, menu, keys))
        ranks, fees = batch_rank(tuple(map(int, atoms)), list(forms), 3)
        for h, menu, keys in menus_and_keys:
            best = max(ranks[0], *(ranks[k] for k in keys))
            slots = tuple(i for (i, _), k in zip(menu, keys, strict=True) if ranks[k] == best)
            outside = ranks[0] == best
            winners[h, menu, price] = slots, outside
            counts['menus_with_multiple_winning_slots'] += len(slots)+int(outside) > 1
        counts['cleared_prices'] += 1
        counts['rank_sort_comparisons'] += fees['sorting_comparisons']
        return price, energy

    def pay_from_ranks(h, menu, price, feedback):
        slots, outside = winners[h, menu, price]
        gains = [h * feedback[i] for i in slots]
        if outside:
            gains.append(0)
        paid = min(gains)
        assert paid == menu_gain(h, menu, price, feedback)
        counts['actual_payments_using_ranks'] += 1
        return paid

    with (patch.object(pay, 'ModularMotherChart', LayeredMotherChart),
          patch.object(pay, 'circulation_price', clear),
          patch.object(pay, 'menu_gain', pay_from_ranks)):
        report = pay.real_tree(side, tree)
    assert counts['cleared_prices'] == report['actual_quotes']
    assert counts['actual_payments_using_ranks'] > 0
    assert counts['menus_with_multiple_winning_slots'] > 0
    assert report['certificate'] == ('feasible' if side > 0 else 'infeasible')
    return dict(report, **counts)


if __name__ == '__main__':
    tree, _, _, _ = funded_tree(6)
    print(json.dumps([run_tree(side, tree) for side in (-1, 1)], sort_keys=True))
