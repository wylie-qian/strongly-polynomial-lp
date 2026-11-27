"""Settle pending parent quotes from independently prepared group branches.

The child queries two actual homogeneous LPs. During its calls we run a
bounded number of elementary group calculations. Only after it returns are
the true masks read and a branch selected. The exact direct cash flows and
the selected branch must agree, including on the return from an invested child.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.check_block_cost import PARAMS
from research.stage21.full_market import CheckpointTree, best_price, median, menu_gain, weighted_leaf
from research.stage22.panel_trace import group_and_point


def feedback(returned, price, labels):
    return tuple((x > y)-(x < y) if x != y else z
                 for x, y, z in zip(returned, price, labels, strict=True))


def prepare(groups, prices, menus, root_cash, local_cash, returning, park, invest, proposals):
    """Yield after one expert/branch update. Never read a child price or label."""
    for group, members in groups.items():
        coordinates = group[1]
        masks = list(product((-1, 1), repeat=len(coordinates)))
        for first in masks:
            lower_feedback = dict(zip(coordinates, first))
            after = {}
            for i in members:
                h, menu = menus[1][i]
                gain = menu_gain(h, menu, prices[1], lower_feedback)
                after[i] = (park[gain]+invest)*local_cash[i]
                yield
            proposals[group, first] = after
            if returning:
                for second in masks:
                    upper_feedback = dict(zip(coordinates, second))
                    upper = {}
                    for i in members:
                        h, menu = menus[0][i]
                        gain = menu_gain(h, menu, prices[0], upper_feedback)
                        upper[i] = park[gain]*root_cash[i]+after[i]
                        yield
                    proposals[group, first, second] = upper


def run_case(sign):
    tree = CheckpointTree(sign, 3, {0: 3, 2: 3}, long_fan=3, inner_fan=3)
    pool, units = tree.pools[3], tree.units[3]
    fee = F(1, 2**60)
    pars = PARAMS[3]
    park = {g: (1-pars.c)*(1+pars.eta*(g-fee)) for g in (-1, 0, 1)}
    groups = defaultdict(list)
    for i, expert in enumerate(pool):
        groups[group_and_point(expert)[0]].append(i)
    root_cash = units.copy()
    stats, physical, root_returns = Counter(), set(), []
    for _ in range(3):
        root_price, root_menus = best_price(pool, root_cash, (), tree.n)
        physical.add(root_price)
        local_cash = [pars.c*w for w in root_cash]
        local_returns = []
        for j in range(3):
            price, menus = best_price(pool, local_cash, (root_price,), tree.n)
            physical.add(price)
            branches = {}
            returning = j == 2
            job = prepare(groups, (root_price, price), (root_menus, menus), root_cash,
                          local_cash, returning, park, pars.c, branches)
            size = sum(len(rows) * (2**len(g[1]) + (4**len(g[1]) if returning else 0))
                       for g, rows in groups.items())
            quantum = (size+2)//3
            spent = 0
            child_cash, outputs = units.copy(), []
            # This independent block starts on its own uniform prior, while
            # its actual global history contains both prices already chosen.
            for call in range(3):
                child_price, child_menus = best_price(pool, child_cash, (root_price, price), tree.n)
                physical.add(child_price)
                x = weighted_leaf((root_price, price, child_price), tree.boosts)
                child_mask = feedback(x, child_price, tree.label(x))
                gs = [menu_gain(h, opts, child_price, child_mask) for h, opts in child_menus]
                assert sum(w*g for w, g in zip(child_cash, gs, strict=True)) <= 0
                child_cash = [w*(park[g]+pars.c) for w, g in zip(child_cash, gs, strict=True)]
                outputs.append(x)
                for _ in range(min(quantum, size-spent)):
                    next(job)
                    spent += 1
                assert spent == min(size, (call+1)*quantum)
                stats["child report windows"] += 1
            # Close the generator to publish the last branch after its last step.
            assert spent == size and next(job, False) is False
            stats["prepared branch entry updates"] += spent
            returned = median(outputs)
            local_returns.append(returned)
            mask = feedback(returned, price, tree.label(returned))
            local_direct = [(park[menu_gain(h, opts, price, mask)]+pars.c)*w
                            for (h, opts), w in zip(menus, local_cash, strict=True)]
            if returning:
                upper_price = median(local_returns)
                root_mask = feedback(upper_price, root_price, tree.label(upper_price))
                root_direct = [park[menu_gain(h, opts, root_price, root_mask)]*w+v
                               for (h, opts), w, v in zip(root_menus, root_cash, local_direct, strict=True)]
                root_returns.append(upper_price)
            for group, members in groups.items():
                first = tuple(mask[c] for c in group[1])
                for i in members:
                    local_cash[i] = branches[group, first][i]
                    assert local_cash[i] == local_direct[i]
                    stats["actual parent entries checked"] += 1
                if returning:
                    second = tuple(root_mask[c] for c in group[1])
                    for i in members:
                        root_cash[i] = branches[group, first, second][i]
                        assert root_cash[i] == root_direct[i]
                        stats["actual parent entries checked"] += 1
            assert sum(root_cash) <= sum(units)
    return {"sign": sign, "result": median(root_returns), "represented experts": int(sum(units)),
            "actual calibration calls": tree.counts["actual label calls"],
            "distinct proposals": len(physical), **dict(stats)}


def check():
    cases = [run_case(sign) for sign in (-1, 1)]
    assert all(row["actual calibration calls"] == 39 and row["child report windows"] == 27 for row in cases)
    return cases


if __name__ == "__main__":
    for result in check():
        print(result)
