"""General six-slot schedule with separate stakes at distances two and three."""

from dataclasses import asdict, dataclass
from fractions import Fraction as F
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage27.rates import BASE, FLOW_SLACK, decimal9
from research.stage28.clip import cross_block_transfers
from research.stage28.rates import EARLY
from research.stage28.tree import dyadic
from research.stage29.pay import FundedTree, certify, parameters, real_tree
from research.stage29.rates import six_slot


@dataclass(frozen=True)
class ReturnTree(FundedTree):
    second_investment: F

    def investment(self, distance):
        if distance == 2:
            return self.second_investment
        return super().investment(distance)


def schedule_parameters():
    tree, alpha, gamma = parameters(
        6, 51249, '5.44192e-10', '.84048624', '.000001277824', '.00041614931',
        '.00002125697', '.12894185', '2.03503632', '.03429943', '.91793287',
        F(2664, 91), '.0180940061', '.97059568')
    return ReturnTree(**asdict(tree), second_investment=dyadic('.00000339077', 48)), alpha, gamma


def checks():
    tree, alpha, gamma = schedule_parameters()
    local = certify(tree, alpha, gamma)
    cross = cross_block_transfers({6: tree}, {6: alpha}, cuts=((6, 6),))
    z = tree.boost_root
    growth = z / (1 + (z*z - 1)*tree.delta)
    # The same small intermediary is used by the kernel proof.
    assert F(2707, 1869) <= growth and 51249**91 * 1869**2664 < 2707**2664
    assert tree.investment(3) == tree.investment(4) and tree.floor(2) == tree.floor(3)
    previous = {'mixed': F('43.296000001'), 'market_bits': F('43.296001001')}
    general, conditional = {}, {}
    for model, old in previous.items():
        bound = six_slot(model, tree.exponent)
        total = F(bound['total'])
        assert 0 < old-total < 1
        general[model] = dict(bound, improvement=decimal9(old-total),
                              since_stage24=decimal9(BASE[model]-total),
                              since_four_power=decimal9(EARLY[model]-total))
        # A counts revoked completed roots. With A <= Õ(N^5), each of
        # the O(N^2) rebuilds still costs the usual peak when it happens.
        conditional[model] = {
            'revoked_roots_at_most_fifth_power': six_slot(model, tree.exponent, periods=1)['total'],
            'slow_calibration_attempts_at_most_one_in_N':
                six_slot(model, tree.exponent, normal=7+FLOW_SLACK)['total'],
        }
    examples = [real_tree(side, tree) for side in (1, -1)]
    assert [case['certificate'] for case in examples] == ['feasible', 'infeasible']
    return {'general': general, 'conditional': conditional, 'tree': local,
            'growth': str(growth), 'cross_block_bound': cross, 'cold_market_examples': examples,
            'activation_without_one_power': 2, 'master_sync_threshold_reached':
                any(F(v['since_stage24']) > 10 for v in general.values())}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
