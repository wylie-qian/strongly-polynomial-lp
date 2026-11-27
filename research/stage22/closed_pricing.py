"""Use the quantized representative price to drive a live, delayed LP market."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.check_market_summary import finite_summary
from research.stage21.full_market import menu_gain
from research.stage22.panel_audit import run
from research.stage22.schedules import grid_price


def run_market(sign):
    price_error = F(1, 8192)
    stats = Counter()

    def price_selector(pool, supplied, history, n):
        menus = [(expert.side, expert.menu(history)) for expert in pool]
        groups = defaultdict(Counter)
        for (side, menu), amount in zip(menus, supplied, strict=True):
            if menu:
                items, bids = zip(*menu)
                groups[side, items][(0, *bids)] += amount
        representatives = []
        for (side, items), amounts in groups.items():
            # At most three direction tests for the two-slot small market.
            # This precision makes the deterministic summary's worst error
            # at most half the allowed pricing error, including exact ties.
            points = finite_summary(amounts, int(12/price_error))
            for point, bank in points.items():
                representatives.append((side, bank, tuple(zip(items, point[1:]))))
        mass = sum(w for _, w, _ in representatives)
        scale = int(2*len(representatives)/price_error)
        banks = [(h, int(scale*w/mass), bids) for h, w, bids in representatives]
        price, value, augments = grid_price(banks, n, scale)
        assert value == sum(u*max([0]+[b-h*price[i] for i,b in bids]) for h,u,bids in banks)
        residual = mass - sum(u for _,u,_ in banks)*mass/scale
        assert 0 <= residual <= price_error*mass/2
        stats["markets with strictly rounded capacity"] += residual > 0
        stats["integer-flow augmentations"] += augments
        stats["representative prices sent"] += 1
        for feedback in product((-1, 1), repeat=n):
            bank_income = sum(u*menu_gain(h, menu, price, feedback) for h,u,menu in banks)
            assert bank_income <= 0
            real_income = sum(w*menu_gain(h, menu, price, feedback)
                              for (h, menu), w in zip(menus, supplied, strict=True))
            assert real_income <= price_error*sum(supplied)
            stats["full-pool feedback checks"] += 1
        return price, menus

    result = run(sign, root_fan=6, float_accounts=True, lagged=True,
                 price_selector=price_selector, price_error=price_error)
    assert result["physical_quotes"] == stats["representative prices sent"] == 42
    assert result["switched_at_root_boundary"] == 2
    assert stats["markets with strictly rounded capacity"] > 0
    return {"sign": sign, "actual LP calls": result["physical_quotes"],
            "distinct proposals": result["distinct_prices"], "replayed frames": result["background_frames_replayed"],
            "published wealth tables": result["switched_at_root_boundary"], **dict(stats)}


if __name__ == "__main__":
    for polarity in (-1, 1):
        print(run_market(polarity))
