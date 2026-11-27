"""Worst-charge certificates for short three-slot histories, plus finite replays."""

from fractions import Fraction as F
from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "research" / "stage21"))

from research.stage17.check_history_index import DirectionTree
from research.stage21.full_market import CheckpointTree
from tree_candidate import certify


def short_history_budget(quotas, explicit_bits, rate):
    """Same arity throughout. Read the index, pricing and oracle charges separately."""
    k, radius_bits = 3, 4
    bit_fee = radius_bits if explicit_bits else 0
    ratio = sum((x - radius_bits) / rate for x in quotas)
    assert ratio > 1
    spent = F(0)
    total = F(89, 4)  # all shared rebuilds
    delay = F(81, 4)  # a restart at the end of a price call
    for x in quotas:
        assert x > radius_bits
        index = k + 1 + (k - 1) * x + bit_fee
        scans = k + 2 + radius_bits + bit_fee
        flow = 3 * k + 1 + radius_bits + bit_fee
        per_quote = max(index, scans, flow, 13, 1 + 2 * radius_bits)
        spent += x
        delay = max(delay, per_quote)
        total = max(total, 2 + spent + per_quote)
    return ratio, spent, delay, total


def check_promotions():
    shuffled = list(range(257))
    Random(2203).shuffle(shuffled)
    deepest_cascade = 0
    for keys in (range(257), reversed(range(257)), shuffled):
        tree = DirectionTree()
        for key in keys:
            promotions = tree.insert(key)
            levels = [level for level, _ in promotions]
            assert levels == list(range(len(levels)))
            assert len(levels) <= tree.root.level + 1
            assert not tree.insert(key)
            deepest_cascade = max(deepest_cascade, len(levels))
    assert deepest_cascade >= 6
    return deepest_cascade


def check_reset_funding():
    from research.stage21.check_block_cost import PARAMS

    c, eta, fee = PARAMS[3].c, PARAMS[3].eta, F(1, 2**60)
    returns = [1 + (1-c)*eta*(gain-fee) for gain in (1, -1)]
    assert min(returns) > 0 and sum(returns) <= 2
    assert 2*returns[0] + returns[1] - 3 == (1-c)*eta*(1-3*fee) > 0


def check_real_prices():
    # Full menu multiplicities, a fresh root after the cut and every feedback
    # from the exact small LP calibration. Only the branch counts are shortened.
    results = []
    for sign, cut in ((-1, 1), (1, 2)):
        tree = CheckpointTree(sign, 3, {0: 3, cut: 3}, long_fan=3, inner_fan=1,
                              fee=F(1, 2**60))
        price, counts = tree.run()
        assert counts["unit starts"] == 4 and counts["detached transfers"] == 3
        expected = 21 if cut == 1 else 15
        assert counts["actual label calls"] == expected
        assert len(tree.calibration.successful) == expected
        assert counts["distinct proposals"] > 1
        results.append((sign, cut, price, counts["distinct proposals"], expected))
    return results


def checks():
    _, rate, _ = certify(3)
    mixed = short_history_budget([F(19, 2)] * 10, False, rate)
    bits = short_history_budget([F(15, 2)] * 15 + [F(13, 2)], True, rate)
    assert mixed == (F(55000, 54993), 95, 23, 120)
    assert bits == (F(55000, 54993), 119, 23, 142)
    for name, answer in (("three-slot mixed", mixed), ("three-slot short bits", bits)):
        print(name, "leaf gain, segment proposal exponent, worst delay, total:", *answer)
    check_reset_funding()
    print("longest single-insertion split cascade:", check_promotions())
    for row in check_real_prices():
        print("real LP sign, cut, returned price, distinct proposals, label calls:", *row)


if __name__ == "__main__":
    checks()
