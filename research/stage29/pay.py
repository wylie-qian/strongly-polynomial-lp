"""Exact checks for a one-unit correction before the internal median."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
import json
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import median, menu_gain, weighted_leaf
from research.stage27.decoder import ModularMotherChart
from research.stage28.cash import original_certificate
from research.stage28.clip import (
    boosted_count,
    cross_block_transfers,
    envelope_probabilities,
    vanished_mass,
)
from research.stage28.rates import sparse_schedule
from research.stage28.threshold_audit import soft_labels
from research.stage28.tree import FEE, Tree, dyadic, lower_log, upper_log


@dataclass(frozen=True)
class FundedTree(Tree):
    active_investment: Q
    first_floor: Q

    def investment(self, distance):
        return self.active_investment if distance == 0 else super().investment(distance)

    def floor(self, distance):
        return self.first_floor if distance == 1 else super().floor(distance)


def parameters(k, r, f1, ftail, c0, c1, ctail, delta, z, eta, rho, rate, alpha, gamma):
    tree = FundedTree(k, r, 1, dyadic(ftail, 40), dyadic(c1, 180), dyadic(ctail, 48),
                      Q(delta), Q(z), dyadic(eta, 32), Q(rho), Q(rate),
                      dyadic(c0, 180), dyadic(f1, 180))
    return tree, Q(alpha), Q(gamma)


PARAMETERS = {
    5: parameters(5, 22701, '.000521', '.2832', '.00000537', '.0003326', '.00005553',
                  '.15065045', '2.04836926', '.05233536', '.79011389', '30.956',
                  '.06234400', '.98137'),
    6: parameters(6, 51901, '4.14e-10', '.3330', '.000001185', '.0004160', '.00002117',
                  '.12887790', '2.03521198', '.03426595', '.91553463', '29.296',
                  '.01805523', '.97078'),
    7: parameters(7, 122501, '3.52e-28', '.3564', '.000000046', '.00051585', '.000008415',
                  '.11295458', '1.98675757', '.02146659', '.96304409', '29.353',
                  '.00546756', '.96385'),
}


def phase_bounds(k, delta, z, rho, alpha, gamma):
    boost = z**2
    normalizer = 1 + (boost - 1) * delta
    density = boost / normalizer
    transfer = density**(k + 1) / rho
    high_mass = delta * density
    count = boosted_count(k, high_mass, alpha)
    assert sum(count) == 1 and sum(j * w for j, w in enumerate(count)) == k * high_mass
    activation = max(w / (comb(k, j) * delta**j * (1-delta)**(k-j))
                     for j, w in enumerate(count))
    reserve = activation / (delta * transfer)
    assert density > 1 and reserve > 0 and 0 < delta < min(high_mass, 1-high_mass)

    hit = 1 - (1 - delta)**k
    middle_hit = 1 - (1 - delta/2)**k
    # For adjacent low/high counts j and j+1 with mixing weight w, the
    # miss probability factors as a**j * b**(k-j-1) * ((1-w)*b + w*a).
    # All three factors are powers of positive affine functions of tested
    # high mass, so the minimum lies at an endpoint. The independent part
    # has constant miss probability (1-delta)**k.
    assert 0 < k * high_mass < k
    bottom = (k * high_mass) // 1
    top_weight = k * high_mass - bottom
    endpoint_misses = []
    for a, b in ((Q(1), 1 - delta / (1-high_mass)), (1 - delta / high_mass, Q(1))):
        endpoint_misses.append(a**bottom * b**(k-bottom-1) * ((1-top_weight)*b + top_weight*a))
    upper = 1 - alpha * (1-hit) - (1-alpha) * min(endpoint_misses)
    assert hit <= upper < 1

    hit_lower, hit_upper = [hit], [upper]
    increase = gamma * transfer / density**k
    assert increase > 1
    beta, age = alpha * increase, 1
    while beta < 1:
        law = envelope_probabilities(delta, normalizer, density, age)
        loss = vanished_mass(law, k, beta, boost)
        one_position_loss = vanished_mass(law, k-1, beta, boost)
        lower = (hit - loss) / (1 - loss)
        assert gamma <= 1 - loss and 2 * middle_hit - loss >= hit
        assert Q(1, 2) < lower <= 2 * middle_hit - k * delta * one_position_loss
        hit_lower.append(lower)
        hit_upper.append(min(Q(1), hit / (1 - loss)))
        beta *= increase
        age += 1
    return transfer, reserve, hit_lower + [hit], hit_upper + [hit]


def certify(tree, alpha, gamma):
    k, r, eta, delta, z, rho = (
        tree.slots, tree.fanout, tree.eta, tree.delta, tree.boost_root, tree.decay,
    )
    growth = z / (1 + (z**2 - 1) * delta)
    assert r % 2 == 1 and growth > 1 and upper_log(r) < tree.exponent * lower_log(growth)
    assert 0 < eta < Q(1, 8) and 0 < alpha < 1 and 0 < gamma < 1 and 0 < rho < 1
    transfer, reserve, hit_lower, hit_upper = phase_bounds(k, delta, z, rho, alpha, gamma)
    assert 0 < tree.first_floor <= tree.tail_floor < 1
    for distance in (1, 2, 3):
        assert upper_log(tree.floor(distance)) < r * lower_log(tree.base(distance))
    c0, c1, c2, ctail = (tree.investment(d) for d in (0, 1, 2, 3))
    assert 0 < c0 < Q(1, 3) and all(0 < c < 1 for c in (c1, c2, ctail))
    activation_entry = c1 / (1 - c1)
    active_entry = c0 / ((1 - c0) * (1 + eta))
    first_dormant_entry = c2 * tree.first_floor / tree.base(2)
    tail_entry = ctail * tree.tail_floor / tree.base(3)
    assert 0 < first_dormant_entry < 1 and 0 < tail_entry < 1
    dormant_offset = reserve * (lower_log(first_dormant_entry)
                                + rho / (1 - rho) * lower_log(tail_entry))

    bad, good = lower_log(1 - eta), lower_log(1 + eta)
    charge = [h * good + (1 - h) * bad for h in hit_lower]
    assert min(charge) > 0
    score = [r * (e/2 + lower_log(1 - c0) - FEE) + dormant_offset
             + lower_log(activation_entry if s == 0 else active_entry)
             for s, e in enumerate(charge)]
    heavy_margin = score[0] - transfer * (max(charge) - bad)
    assert heavy_margin > 0
    light_margins = [score[min(s+1, len(score)-1)] - transfer * (e - h*bad)
                     for s, (e, h) in enumerate(zip(charge, hit_upper, strict=True))]
    assert min(light_margins) > 0

    root_slope = (charge[-1]/2 + lower_log(1-c0) - FEE
                  + reserve * (lower_log(tree.base(1)) + rho * lower_log(tree.base(2))
                               + rho**2 / (1-rho) * lower_log(tree.base(3))))
    assert root_slope > 0
    for d in (1, 2, 3):
        locked = tree.base(d)
        sent = tree.investment(d) * (1 - tree.floor(d - 1))
        assert locked + sent == 1 and 0 < sent < 1
    return {'fanout': r, 'tree_rate_upper': str(tree.exponent),
            'heavy_margin': float(heavy_margin), 'light_margin': float(min(light_margins)),
            'root_slope': float(root_slope), 'activation_hit_upper': float(hit_upper[0]),
            'light_phases': len(charge) - 2}


def feedback(y, x, labels):
    return tuple((1 if b > a else -1) if a != b else h
                 for a, b, h in zip(y, x, labels, strict=True))


def shifted_menu_gain(surpluses, direction):
    """Worst tied derivative payoff of max(0, max(surplus)-1)."""
    options = ((0, 0), *((score - 1, sign)
                         for score, sign in zip(surpluses, direction, strict=True)))
    maximum = max(score for score, _ in options)
    return min(sign for score, sign in options if score == maximum)


def payoff_audit():
    counts = {'label_responses': 0, 'safe_menus': 0, 'strong_menus': 0, 'no_hit_menus': 0}
    for side, threshold, surplus, movement in product(
        (-1, 1), (0, 1), product(range(-2, 4), repeat=3), product(range(-2, 3), repeat=3),
    ):
        at_child = tuple(a - side*x for a, x in zip(surplus, movement, strict=True))
        maximum = max(at_child)
        allowed = [(side,) if a >= maximum - 1 else (-1, 1) for a in at_child]
        for labels in product(*allowed):
            corrected = tuple(a - side*z for a, z in zip(at_child, labels, strict=True))
            assert max(corrected) == maximum - 1
            direction = tuple(side*v for v in feedback((0, 0, 0), movement, labels))
            assert all(sign == 1 for sign, a in zip(direction, surplus, strict=True) if a >= maximum)
            counts['label_responses'] += 1
            for menu in product(range(3), repeat=2):
                amounts = tuple(surplus[i] - threshold for i in menu)
                gain = shifted_menu_gain(amounts, tuple(direction[i] for i in menu))
                assert -1 <= gain <= 1
                if maximum <= threshold + 1:
                    assert max(corrected) <= threshold and gain >= 0
                    counts['safe_menus'] += 1
                if maximum > threshold + 1 and max(amounts) + threshold >= maximum:
                    assert gain == 1
                    counts['strong_menus'] += 1
                if max(amounts) <= 0:
                    assert gain == 0
                    counts['no_hit_menus'] += 1
    assert all(v > 0 for v in counts.values())
    return counts


def market_audit():
    menus = [(1, Q(1), [(0, 2), (1, 0)]),
             (-1, Q(2), [(1, 3), (2, 0)]),
             (1, Q(1, 2), [(2, 1), (0, -2)])]
    price, _ = circulation_price(menus, 3)
    assert all(Q(x).denominator == 1 for x in price)
    for direction in product((-1, 1), repeat=3):
        total = Q(0)
        for side, wealth, menu in menus:
            g = shifted_menu_gain([b + 1 - side*price[i] for i, b in menu],
                                  [side*direction[i] for i, _ in menu])
            total += wealth * g
        assert total <= 0
    return 8


def real_tree(side, tree=None):
    """Exercise the changed timing on a tiny market with an actual slot cut."""
    chart = ModularMotherChart(((Q(1), Q(side)),), (0,))
    assert not chart.learned
    fans, cut = (3, 1, 3, 1), 2
    radius, depth = 2, len(fans)
    proposal_bound = depth * (2*radius+depth+1)
    query_bound = proposal_bound + depth
    delta, boost = Q(1, 10), Q(4)
    normalizer = 1 + (boost-1)*delta
    assert (2/normalizer)**len(fans) > 4
    # The two true circuit magnitudes are equal. Use common demand two.
    demand, guesses = 2, (-radius, radius)
    estimates = tuple(product(range(2), guesses))
    pivots = (None, *product(range(len(fans)), range(2), guesses))
    root = dict.fromkeys(product((-1, 1), product(estimates, repeat=2), pivots), Q(1))
    counts = Counter()
    if tree is None:
        tree = PARAMETERS[6][0]

    def legal_leaf(path):
        masses, thresholds = (Q(1, 2), Q(1, 2)), {0}
        for proposal in path:
            d = tuple(demand-side*y for y in proposal)
            order = sorted(range(2), key=lambda i: (-d[i], i))
            raised = [Q(0), Q(0)]
            for i in order:
                raised[i] = min(masses[i], delta-sum(raised))
            new_thresholds = set()
            for t in thresholds:
                light = sum(masses[i] for i in range(2) if d[i] > t) <= delta
                children = {t+1} if light else {d[i] for i in range(2) if raised[i] > 0}
                assert all(u > t and all(raised[i] == masses[i]
                                         for i in range(2) if d[i] > u) for u in children)
                new_thresholds.update(children)
            thresholds = new_thresholds
            masses = tuple((masses[i]+(boost-1)*raised[i])/normalizer for i in range(2))
        result = weighted_leaf(path, (boost,)*len(path))
        assert all(max(demand-side*x for x in result) <= t for t in thresholds)
        counts['legal_leaf_thresholds'] += len(thresholds)
        return result

    def visit(funds, path):
        level = len(path)
        if level == len(fans):
            return legal_leaf(path), funds
        results = []
        for _ in range(fans[level]):
            crossing = level + 1 == cut
            active, parked, sent = {}, {}, {}
            quotes = Counter()
            for key, amount in funds.items():
                h, slots, pivot = key
                distance = 0 if pivot is None else max(0, pivot[0]-level+1)
                part = tree.investment(distance)
                if crossing and distance > 0:
                    part *= 1-tree.floor(distance-1)
                parked[key], sent[key] = (1-part)*amount, part*amount
                if distance == 0:
                    offset = level + 1
                    if pivot is not None:
                        j, i, guess = pivot
                        offset = guess-h*path[j][i]+level-j
                    menu = tuple((i, b-offset) for i, b in slots)
                    active[key] = menu
                    quotes[h, menu] += parked[key]
            price, _ = circulation_price([(h, w, menu) for (h, menu), w in quotes.items()], 2)
            bound = max(abs(b) for _, menu in quotes for _, b in menu)
            price = tuple(max(-bound, min(bound, p)) for p in price)
            assert max(map(abs, price)) <= (level+1)*(2*radius+depth+1)
            next_path = (*path, price)
            if crossing:
                projection = {(h, slots, pivot): (h, slots[:1], pivot) for h, slots, pivot in sent}
                child_groups = {(h, slots, pivot): (h, slots[0][0], None if pivot is None else pivot[:2])
                                for h, slots, pivot in dict.fromkeys(projection.values())}
                parent_groups = {key: child_groups[p] for key, p in projection.items()}
                # All live bid guesses within one physical group share its prior.
                number = Counter(child_groups.values())
                pooled = Counter()
                for key, amount in sent.items():
                    pooled[parent_groups[key]] += amount
                child_funds = {key: pooled[group] / number[group] for key, group in child_groups.items()}
                x, refunded = visit(child_funds, next_path)
                child_returns = Counter()
                for key, amount in refunded.items():
                    child_returns[child_groups[key]] += amount
                returned = {key: sent[key] * child_returns[group] / pooled[group]
                            for key, group in parent_groups.items()}
                assert sum(returned.values()) == sum(refunded.values())
                counts['slot_cuts'] += 1
            else:
                x, returned = visit(sent, next_path)
            assert sum(returned.values()) <= sum(sent.values())
            assert max(map(abs, x)) <= query_bound
            labels, _ = soft_labels(chart, x)
            direction = feedback(price, x, labels)
            change = {key: menu_gain(key[0], menu, price, direction)
                      for key, menu in active.items()}
            assert sum(parked[key]*g for key, g in change.items()) <= 0
            updated = {key: w*(1+tree.eta*change.get(key, 0)) + returned[key]
                       for key, w in parked.items()}
            assert all(w > 0 for w in updated.values()) and sum(updated.values()) <= sum(funds.values())
            funds = updated
            corrected = tuple(p+z for p, z in zip(x, labels, strict=True))
            assert max(demand-side*p for p in corrected) == max(demand-side*p for p in x)-1
            assert max(map(abs, corrected)) <= query_bound
            counts['largest_absolute_proposal'] = max(counts['largest_absolute_proposal'], *map(abs, price))
            counts['largest_absolute_query'] = max(counts['largest_absolute_query'], *map(abs, x))
            counts['largest_absolute_corrected_price'] = max(counts['largest_absolute_corrected_price'],
                                                              *map(abs, corrected))
            counts['actual_quotes'] += 1
            counts['cash_updates'] += len(funds)
            results.append(corrected)
        return median(results), funds

    result, _ = visit(root, ())
    certificate = original_certificate(side, result[0])
    assert certificate == ('feasible' if side == 1 else 'infeasible')
    assert counts['largest_absolute_proposal'] > 0 and counts['slot_cuts'] > 0
    return {'side': side, 'root': result, 'certificate': certificate, **counts}


def checks():
    local = {k: certify(*entry) for k, entry in PARAMETERS.items()}
    trees = {k: entry[0] for k, entry in PARAMETERS.items()}
    cross = cross_block_transfers(trees, {k: entry[1] for k, entry in PARAMETERS.items()},
                                  cuts=((7, 7), (7, 6), (6, 6), (6, 5), (5, 5)))
    rates = {k: tree.exponent for k, tree in trees.items()}
    tree_only = {'mixed': sparse_schedule('mixed', (6,), rates),
                 'market_bits': sparse_schedule('market_bits', (6, 5), rates)}
    return {'local': local, 'cross_block_transfer_upper': cross,
            'tree_only': tree_only,
            'payoff_audit': payoff_audit(), 'integer_market_directions': market_audit(),
            'real_trees': [real_tree(side) for side in (1, -1)]}


if __name__ == '__main__':
    print(json.dumps(checks(), indent=2))
