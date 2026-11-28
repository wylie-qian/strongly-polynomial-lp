"""Exact checks for a return-dependent, pivot-free price tree."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
import json
from math import prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import median, menu_gain, weighted_leaf
from research.stage27.decoder import ModularMotherChart
from research.stage28.cash import original_certificate
from research.stage28.threshold_audit import feedback, soft_labels
from research.stage28.tree import FEE, dyadic, lower_log, upper_log
from research.stage29.rates import six_slot


DROP_FRACTION = Q(1, 200)


@dataclass(frozen=True)
class Parameters:
    slots: int
    delta: Q
    boost_root: Q
    eta: Q
    stake: Q
    fanout: int
    rate: Q

    @property
    def boost(self):
        return self.boost_root**2

    @property
    def normalizer(self):
        return 1 + (self.boost - 1) * self.delta


def parameters(k, delta, z, eta, stake, r, rate):
    return Parameters(k, Q(delta), Q(z), dyadic(eta, 32), dyadic(stake, 48), r, Q(rate))


PARAMETERS = {
    5: parameters(5, '.15525', '2.056', '.0735', '.000137', 7301, '28.28'),
    6: parameters(6, '.13215', '2.056', '.048', '.00005555', 18021, '26.81'),
    7: parameters(7, '.11568', '2.028', '.0315', '.00002106', 47501, '26.96'),
}


def certify(p):
    """Checks for a bound on descending loss-making probes of each failed node."""
    assert p.fanout % 2 == 1 and 0 < p.delta < Q(1, 2)
    assert 0 < p.eta < Q(1, 8) and 0 < p.stake < 1
    growth = p.boost_root / p.normalizer
    density = p.boost / p.normalizer
    assert growth > 1 and upper_log(p.fanout) < p.rate * lower_log(growth)
    hit = 1 - (1 - p.delta)**p.slots
    good, bad = lower_log(1 + p.eta), lower_log(1 - p.eta)
    charge = hit * good + (1 - hit) * bad
    slope = charge / 2 + DROP_FRACTION * bad + lower_log(1 - p.stake) - FEE
    assert charge > 0 and slope > 0
    entry = p.stake / ((1 - p.stake) * (1 + p.eta))
    transfer = density**p.slots
    margin = p.fanout * slope + lower_log(entry) - transfer * (charge - bad)
    assert margin > 0
    return {'fanout': p.fanout, 'rate': str(p.rate), 'margin': float(margin),
            'slope': float(slope), 'same_block_transfer': float(transfer)}


@dataclass
class PaidProbe:
    proposal: tuple
    labels: tuple
    child: 'Node'
    corrected: tuple


@dataclass
class Node:
    result: tuple
    probes: list


def surplus(h, demands, price):
    return tuple(a - h * p for a, p in zip(demands, price, strict=True))


def strong_set(y, child_maximum, level):
    return tuple(i for i, score in enumerate(y) if score >= max(level + 2, child_maximum - 1))


def promote(weights, required, delta, boost):
    """Fully boost required atoms and fill the remainder in fixed index order."""
    required = set(required)
    raised = [weight if i in required else Q(0) for i, weight in enumerate(weights)]
    spare = delta - sum(raised)
    assert spare >= 0
    for i, weight in enumerate(weights):
        extra = min(spare, weight - raised[i])
        raised[i] += extra
        spare -= extra
    assert spare == 0
    normalizer = 1 + (boost - 1) * delta
    result = tuple((weight + (boost - 1) * extra) / normalizer
                   for weight, extra in zip(weights, raised, strict=True))
    assert sum(result) == 1
    assert all(result[i] == weights[i] * boost / normalizer for i in required)
    return result


def check_local_payments():
    counts = Counter()
    for h, level, y, x in product((-1, 1), (0, 1), product(range(-2, 5), repeat=2),
                                  product(range(-3, 5), repeat=2)):
        maximum = max(x)
        required = strong_set(y, maximum, level)
        possible = [(h,) if value >= maximum - 2 else (-1, 1) for value in x]
        displacement = tuple(h * (a - b) for a, b in zip(y, x, strict=True))
        for labels in product(*possible):
            direction = feedback((0, 0), displacement, labels)
            correction = tuple(a - h * z for a, z in zip(x, labels, strict=True))
            assert max(correction) == maximum - 1
            counts['calibrated_label_cases'] += 1
            for menu in product(range(2), repeat=2):
                gain = menu_gain(h, tuple((i, y[i] - level - 1) for i in menu), (0, 0), direction)
                if maximum <= level + 2:
                    assert gain >= 0
                    counts['nonnegative_menu_cases'] += 1
                if any(i in required for i in menu):
                    assert gain == 1
                    counts['strong_menu_cases'] += 1
                assert -1 <= gain <= 1
    return dict(counts)


def check_transfers():
    weights = (Q(1, 20), Q(1, 10), Q(17, 20))
    counts = Counter()
    for p in PARAMETERS.values():
        density = p.boost / p.normalizer
        for required in ((), (0,), (1,)):
            renewed = promote(weights, required, p.delta, p.boost)
            for k in (p.slots, p.slots-1):
                for slots in product(range(len(weights)), repeat=k):
                    parent = prod(weights[i] for i in slots)
                    child = prod(renewed[i] for i in slots)
                    assert child <= parent * density**k
                    counts['retained_tuple_checks'] += 1
                    counts['sharp_transfers'] += child == parent * density**k
                if k < p.slots:
                    # The extra parent slot is integrated out without changing cash.
                    lifted = {(keys, tail): prod(renewed[i] for i in keys) * weights[tail]
                              for keys in product(range(len(weights)), repeat=k)
                              for tail in range(len(weights))}
                    assert sum(lifted.values()) == 1
                    for keys, tail in lifted:
                        parent = prod(weights[i] for i in (*keys, tail))
                        assert lifted[keys, tail] <= parent * density**k
                        counts['lifted_tuple_checks'] += 1
    assert counts['sharp_transfers'] > 0
    return dict(counts)


def rounded_ratio(numerator, denominator, bits=24):
    a = numerator / denominator
    assert a > 0
    unit = Q(1, 2**bits)
    while unit > a / 2**(bits-1):
        unit /= 2
    while unit <= a / 2**bits:
        unit *= 2
    rounded = (a // unit) * unit
    assert (1 - Q(1, 2**(bits-1))) * a <= rounded <= a
    return rounded


def full_price(funds, level, n):
    quotes = Counter()
    menus = {}
    for (h, bids), amount in funds.items():
        menu = tuple((i, b - level - 1) for i, b in bids)
        menus[h, bids] = menu
        quotes[h, menu] += amount
    price, _ = circulation_price([(h, w, menu) for (h, menu), w in quotes.items()], n)
    bound = max(abs(b) for _, menu in quotes for _, b in menu)
    price = tuple(max(-bound, min(bound, p)) for p in price)
    assert all(Q(p).denominator == 1 for p in price)
    return price, menus


def group_key(key):
    h, menu = key
    return h, tuple(i for i, _ in menu)


def real_tree(side, demand=2, guesses=tuple(range(-2, 3))):
    chart = ModularMotherChart(((Q(1), Q(side)),), (0,))
    assert not chart.learned
    k, child_k, cut = 2, 1, 2
    fans = (3, 1, 3, 1)
    p = PARAMETERS[6]
    n, demands = 2, (demand, demand)
    assert (p.boost_root / p.normalizer)**len(fans) > 2*n
    assert demand in guesses
    radius = max(map(abs, guesses))
    query_bound = len(fans) + radius + len(fans)
    slots = tuple(product(range(n), guesses))
    root = dict.fromkeys(product((-1, 1), product(slots, repeat=k)), Q(1))
    counts = Counter()

    def visit(funds, path):
        level = len(path)
        if level == len(fans):
            return Node(weighted_leaf(path, (p.boost,)*len(path)), []), funds
        probes = []
        for _ in range(fans[level]):
            parked = {key: (1 - p.stake) * value for key, value in funds.items()}
            sent = {key: p.stake * value for key, value in funds.items()}
            price, menus = full_price(parked, level, n)
            history = (*path, price)
            if len(history) == cut:
                destination = {key: (key[0], key[1][:child_k]) for key in sent}
                child_keys = dict.fromkeys(destination.values())
                pooled = Counter()
                for key, amount in sent.items():
                    pooled[group_key(destination[key])] += amount
                counts_by_group = Counter(map(group_key, child_keys))
                child_funds = {key: pooled[group_key(key)] / counts_by_group[group_key(key)]
                               for key in child_keys}
                assert sum(child_funds.values()) == sum(sent.values())
                child, refunded = visit(child_funds, history)
                totals = Counter()
                for key, amount in refunded.items():
                    totals[group_key(key)] += amount
                multipliers = {g: rounded_ratio(totals[g], amount)
                               for g, amount in pooled.items()}
                returned = {key: value * multipliers[group_key(destination[key])]
                            for key, value in sent.items()}
                assert sum(returned.values()) <= sum(refunded.values()) <= sum(sent.values())
                counts['slot_cuts'] += 1
                counts['strict_refunds'] += sum(multipliers[g] * pooled[g] < totals[g] for g in pooled)
            else:
                child, returned = visit(sent, history)
            x = child.result
            labels, _ = soft_labels(chart, x)
            direction = feedback(price, x, labels)
            gains = {key: menu_gain(key[0], menu, price, direction) for key, menu in menus.items()}
            assert sum(parked[key] * gain for key, gain in gains.items()) <= 0
            for direc in product((-1, 1), repeat=n):
                assert sum(parked[key] * menu_gain(key[0], menu, price, direc)
                           for key, menu in menus.items()) <= 0
                counts['clearing_directions'] += 1
            updated = {key: value * (1 + p.eta * (gains[key] - FEE)) + returned[key]
                       for key, value in parked.items()}
            assert min(updated.values()) > 0 and sum(updated.values()) <= sum(funds.values())
            funds = updated
            corrected = tuple(a + z for a, z in zip(x, labels, strict=True))
            assert max(surplus(side, demands, corrected)) == max(surplus(side, demands, x)) - 1
            assert max(map(abs, price)) <= radius + level + 1
            assert max(map(abs, corrected)) <= query_bound
            counts['cleared_quotes'] += 1
            counts['cash_updates'] += len(funds)
            probes.append(PaidProbe(price, labels, child, corrected))
        return Node(median([probe.corrected for probe in probes]), probes), funds

    def check_path(v, weights, level, on_charged_path):
        """Inspect all realized child returns for this small true circuit."""
        own_max = max(surplus(side, demands, v.result))
        if not v.probes:
            if on_charged_path:
                assert own_max <= level
            return
        if own_max > level:
            counts['failed_internal_nodes'] += 1
            counts['failed_reached_nodes'] += on_charged_path
        bad, descending = 0, 0
        for probe in v.probes:
            maximum = max(surplus(side, demands, probe.child.result))
            on_proposal = surplus(side, demands, probe.proposal)
            required = strong_set(on_proposal, maximum, level)
            mass = sum(weights[i] for i in required)
            if maximum >= own_max + 1:
                bad += 1
            if level + 2 < maximum < own_max + 1 and mass < p.delta:
                descending += 1
            if mass >= p.delta:
                counts['strong_probes'] += 1
            next_weights = weights if mass > p.delta else promote(weights, required, p.delta, p.boost)
            charge_child = (on_charged_path and own_max > level
                            and maximum >= own_max + 1 and mass < p.delta)
            check_path(probe.child, next_weights, level+1, charge_child)
        assert bad * 2 >= len(v.probes) + 1
        if own_max > level:
            assert descending <= DROP_FRACTION * len(v.probes)

    result, _ = visit(root, ())
    check_path(result, (Q(1, n),)*n, 0, True)
    certificate = original_certificate(side, result.result[0])
    assert certificate == ('feasible' if side == 1 else 'infeasible')
    assert counts['cleared_quotes'] > 0 and counts['slot_cuts'] > 0 and counts['strict_refunds'] > 0
    return {'side': side, 'demand': demand, 'result': result.result, 'certificate': certificate,
            'root_surplus': max(surplus(side, demands, result.result)), **dict(counts)}


def declining_path():
    """Real labels and individually clearable quotes on a five-layer counterexample path."""
    chart = ModularMotherChart(((Q(1), Q(1)),), (0,))
    p = PARAMETERS[6]
    n, depth, h = 2, 5, 1
    demands = (2, 2)
    path_surpluses = (20, 18, 12, 4, 0)
    expected_maxima = (95, 96, 97, 18, 17, 12)
    assert (p.boost_root / p.normalizer)**depth > 2*n
    counts = Counter()

    def node(history, main):
        level = len(history)
        if level == depth:
            return Node(weighted_leaf(history, (p.boost,)*depth), [])
        probes = []
        for i in range(3):
            on_path = main and i == 0
            score = path_surpluses[level] if on_path else 100
            bid = demands[0] - score
            # For this local audit each quote has its own two-sided anchors.
            menus = [(side, Q(9), [(j, side * bid)]) for j, side in product(range(n), (1, -1))]
            # Include the actual true menu, whose objective is 1-Lipschitz in infinity norm.
            menus.append((h, Q(1), [(j, demands[j] - level - 1) for j in range(n)]))
            y, _ = circulation_price(menus, n)
            assert y == (bid,)*n
            child = node((*history, y), on_path)
            x = child.result
            z, _ = soft_labels(chart, x)
            assert z == (1,)*n
            v = feedback(y, x, z)
            paid = [w * (1 + p.eta * (menu_gain(sign, menu, y, v) - FEE))
                    for sign, w, menu in menus]
            assert min(paid) > 0 and sum(paid) <= sum(w for _, w, _ in menus)
            probes.append(PaidProbe(y, z, child, tuple(a+b for a, b in zip(x, z, strict=True))))
            counts['locally_cleared_quotes'] += 1
        return Node(median([probe.corrected for probe in probes]), probes)

    root = node((), True)
    v, weights = root, (Q(1, 2), Q(1, 2))
    maximum = max(surplus(h, demands, v.result))
    maxima = [maximum]
    for level, score in enumerate(path_surpluses):
        probe = v.probes[0]
        y, x, v = probe.proposal, probe.child.result, probe.child
        child_maximum = max(surplus(h, demands, x))
        maxima.append(child_maximum)
        on_proposal = surplus(h, demands, y)
        assert set(on_proposal) == {score} and child_maximum > level + 1
        required = strong_set(on_proposal, child_maximum, level)
        assert not required
        weights = promote(weights, required, p.delta, p.boost)
        if child_maximum < maximum + 1 and child_maximum > level + 2:
            counts['descending_unsafe_probes'] += 1
            if score >= level + 1:
                direction = feedback(y, x, probe.labels)
                assert menu_gain(h, ((0, demands[0]-level-1),), y, direction) == -1
                counts['descending_losses'] += 1
        maximum = child_maximum
    assert tuple(maxima) == expected_maxima and maxima[-1] > depth
    assert counts['descending_losses'] > 0
    return {'ancestor_proposal_surpluses': path_surpluses, 'returned_maxima': maxima,
            'leaf_threshold': depth, 'root': root.result, **dict(counts)}


def checks():
    local = {k: certify(p) for k, p in PARAMETERS.items()}
    schedules = {m: six_slot(m, PARAMETERS[6].rate) for m in ('mixed', 'market_bits')}
    full_trees = [real_tree(h) for h in (1, -1)]
    failed_trees = [real_tree(h, 8, (-8, 0, 8)) for h in (1, -1)]
    assert all(row['root_surplus'] > 0 and row['failed_internal_nodes'] > 1
               for row in failed_trees)
    return {'conditional_only': True, 'per_node_drop_fraction': str(DROP_FRACTION),
            'local': local, 'conditional_schedules': schedules,
            'payoff_audit': check_local_payments(), 'transfer_audit': check_transfers(),
            'real_trees': full_trees, 'failed_root_trees': failed_trees,
            'declining_path': declining_path()}


if __name__ == '__main__':
    print(json.dumps(checks(), indent=2))
