"""Directional majority certificates and exact cold-market path checks."""

from bisect import bisect_right
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage16.check_basis import box_maxima
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import median, menu_gain, weighted_leaf
from research.stage25.calibration import basis_tableau
from research.stage27.decoder import Restart, pow2
from research.stage27.rates import FLOW_SLACK, decimal9
from research.stage28.cash import original_certificate
from research.stage28.tree import FEE
from research.stage29.pay import feedback
from research.stage31.decoder import LayeredMotherChart
from research.stage31.rates import strict_quota
from research.stage32.early import certified_price
from research.stage32.rates import PREFIX_RATES, schedule
from research.stage32.transfer import FIVE_RATE, SIX_RATE, phase_parameters
from research.stage32.visibility import certified_gap


SIDES = (-1, 1)


@dataclass(frozen=True)
class Probe:
    proposal: tuple
    raw: tuple
    labels: tuple
    gaps: dict
    corrected: tuple
    graphs: tuple = ()

    def cutoff(self, i, h):
        return min(h*self.corrected[i], h*self.raw[i]+1-self.gaps[h][i])


def majority_return(history, fanout, known):
    """Intersect the two independent directional majority intervals."""
    need = fanout//2 + 1
    if len(history) < need:
        return None
    price = []
    for i, side in enumerate(known):
        column = [j.corrected[i] for j in history]
        low, high = min(column), max(column)
        if side >= 0:
            low = max(low, sorted(j.cutoff(i, 1) for j in history)[need-1])
        if side <= 0:
            high = min(high, -sorted(j.cutoff(i, -1) for j in history)[need-1])
        if low > high:
            return None
        price.append(low)
    return tuple(price)


def cross_count(history, known):
    """Exact count of incompatible ordered pairs, maximized over unknown slots."""
    count = 0
    for i, h in enumerate(known):
        if h:
            continue
        minus = sorted(j.cutoff(i, -1) for j in history)
        cross = sum(len(minus)-bisect_right(minus, -j.cutoff(i, 1)) for j in history)
        count = max(count, cross)
    return count


def compatible_pair_bound(history, i, h, need):
    """Exact directional threshold over singleton or two-slot label hypotheses."""
    other = 1-i
    lower, upper = [], []
    for child in history:
        sign = h*(child.raw[other]-child.raw[i])
        gap_i = child.gaps[h][i]
        gap_k = child.gaps[h][other]
        if gap_i:
            lower.append(sign+gap_i)
        if gap_k:
            upper.append(sign-gap_k)
    if lower and upper and max(lower) > min(upper):
        return None
    b = max(lower) if lower else min(h*(p.corrected[other]-p.corrected[i])
                                     for p in history)
    demands = [(-max(-h*j.corrected[i], b-h*j.corrected[other])) for j in history]
    return sorted(demands)[need-1], b


def fundamental_sides(rows, pivots):
    """Certify signs from actual nonnegative basic rows and null circuits."""
    n = len(rows[0])
    positive = basis_tableau(rows, pivots)
    found = [0]*n
    for row in positive:
        if min(row) >= 0:
            for i, x in enumerate(row):
                if x > 0:
                    found[i] = 1
    for k in range(n):
        if k in pivots:
            continue
        vector = [Q(int(i == k)) for i in range(n)]
        for j, i in enumerate(pivots):
            vector[i] = -positive[j][k]
        assert all(sum(a*b for a, b in zip(row, vector, strict=True)) == 0 for row in rows)
        if min(vector) >= 0:
            for i, x in enumerate(vector):
                if x > 0:
                    assert found[i] in (0, -1)
                    found[i] = -1
    return tuple(found)


def actual_reply(chart, x):
    positive, negative, pivots, *_ = chart.reply(tuple(map(Q, x)))
    error = len(x)*chart.error
    widths = {h: tuple(box_maxima(rows, -error, Q(2))) if rows else (Q(0),)*len(x)
              for h, rows in ((1, positive), (-1, negative))}
    gaps = {h: tuple(certified_gap(a, error, 1) for a in widths[h]) for h in SIDES}
    labels = tuple(1 if a >= b else -1 for a, b in zip(widths[1], widths[-1], strict=True))
    return labels, gaps, pivots, (tuple(positive), tuple(negative))


class ColdMarket:
    """One fixed block with physical stage-32 stakes and exact local settlement."""

    def __init__(self, power, side, guesses, fans):
        row = (Q(1), side*pow2(power))
        self.chart = LayeredMotherChart((row,), (0,))
        assert not self.chart.learned
        self.fans, self.true_side = tuple(fans), side
        self.demands = (2, 2+power) if side == 1 else (2+power, 2)
        self.parameters, _, _, _, self.eta, self.stake = phase_parameters(6)
        self.known, self.counts = [0, 0], Counter()
        self.finished = []
        keys = tuple(product(range(2), guesses))
        pivots = (None, *product(range(len(fans)), keys))
        self.opening = Counter((h, tuple(sorted(slots)), p)
                               for h, slots, p in product(SIDES, product(keys, repeat=2), pivots))

    def quote(self, path, wealth):
        depth = len(path)
        offers, active, sent = Counter(), {}, {}
        for key, amount in wealth.items():
            h, slots, pivot = key
            distance = 0 if pivot is None else max(0, pivot[0]-depth+1)
            if distance:
                sent[key] = amount * self.parameters.investment(distance)
                continue
            phase = len(self.eta)-1 if pivot is None else min(len(self.eta)-1,
                                                              depth-pivot[0]-1)
            sent[key] = amount*self.stake[phase]
            offset = depth+1
            if pivot is not None:
                start, (i, guess) = pivot
                offset = guess-h*path[start][i]+depth-start
            menu = tuple((i, a-offset) for i, a in slots)
            active[key] = self.eta[phase], menu
            offers[h, menu] += self.eta[phase]*(amount-sent[key])
        price, _ = circulation_price([(h, w, m) for (h, m), w in offers.items()], 2)
        bound = max(abs(b) for _, m in offers for _, b in m)
        return tuple(min(bound, max(-bound, v)) for v in price), sent, active

    def visit(self, path, wealth, stop, use_support):
        depth = len(path)
        if depth == len(self.fans):
            return weighted_leaf(path, (self.parameters.boost_root**2,)*depth), wealth
        history = []
        fanout = self.fans[depth]
        for _ in range(fanout):
            y, sent, active = self.quote(path, wealth)
            self.counts['cleared_markets'] += 1
            x, returned = self.visit((*path, y), sent, stop, use_support)
            assert sum(returned.values()) <= sum(sent.values())
            self.counts['calibration_attempts'] += 1
            z, gaps, pivots, graphs = actual_reply(self.chart, x)
            for i, certified in enumerate(fundamental_sides(self.chart.rows, pivots)):
                if certified:
                    assert self.known[i] in (0, certified)
                    self.known[i] = certified
            v = feedback(y, x, z)
            updated = {}
            for key, amount in wealth.items():
                eta, bids = active.get(key, (Q(0), ()))
                gain = menu_gain(key[0], bids, y, v)
                updated[key] = (amount-sent[key])*(1+eta*(gain-FEE)) + returned[key]
                assert updated[key] > 0
            assert sum(updated.values()) <= sum(wealth.values())
            self.counts['settlements'] += len(updated)
            self.counts['quotes'] += 1
            wealth = updated
            corrected = tuple(p+s for p, s in zip(x, z, strict=True))
            d = tuple(a-self.true_side*p for a, p in zip(self.demands, x, strict=True))
            for j in range(2):
                assert max(d)-d[j] >= gaps[self.true_side][j]
            assert (max(a-self.true_side*p for a, p in zip(self.demands, corrected, strict=True))
                    == max(d)-1)
            history.append(Probe(y, x, z, gaps, corrected, graphs))
            signs = tuple(self.known) if use_support else (0, 0)
            early = majority_return(history, fanout, signs)
            if stop and early is not None and len(history) < fanout:
                self.finished.append((path, tuple(history), early))
                return early, wealth
        price = median(tuple(j.corrected for j in history))
        self.finished.append((path, tuple(history), price))
        return price, wealth

    def run(self, stop=False, use_support=False):
        while True:
            try:
                root, _ = self.visit((), self.opening, stop, use_support)
                return root
            except Restart:
                self.counts['actual_restarts'] += 1
                self.finished.clear()
                assert self.counts['actual_restarts'] <= 6


def inspect_market(power, side, bound, fans, stop=False, use_support=False):
    market = ColdMarket(power, side, (-bound, bound), fans)
    root = market.run(stop=stop, use_support=use_support)
    return market, root


def path_record(history):
    return [{'y': p.proposal, 'x': p.raw, 'z': p.labels, 's': p.corrected,
             'gaps': p.gaps} for p in history]


def check_crossings():
    counts = Counter()
    # For one coordinate a child gives a nonempty interval [L,U].
    intervals = [(lo, hi) for lo, hi in product(range(-2, 3), repeat=2) if lo <= hi]
    for fanout in (3, 5):
        m = fanout//2 + 1
        for t in range(m, fanout):
            for data in product(intervals, repeat=t):
                plus, minus = zip(*((a, -b) for a, b in data), strict=True)
                crossed = sum(a+b > 0 for a, b in product(plus, minus))
                assert crossed <= t*(t-1)//2
                if sorted(plus)[m-1]+sorted(minus)[m-1] > 0:
                    assert crossed >= (t-m+1)**2
                    counts['strict_crossing_certificates'] += 1
                counts['interval_prefixes'] += 1
    return dict(counts)


def run_hard_worlds():
    fans = (5, 1, 1, 1, 1)
    controls = {}
    worlds = {}
    for h in SIDES:
        market, price = inspect_market(50, h, 100, fans, stop=True)
        assert len(market.finished[-1][1]) == 5 and market.counts['actual_restarts'] == 1
        worlds[h] = market, price
        control, supported = inspect_market(50, h, 100, fans, stop=True, use_support=True)
        assert len(control.finished[-1][1]) == 3
        assert original_certificate(h*pow2(50), supported[0]) == (
            'feasible' if h == 1 else 'infeasible')
        controls[h] = {'price': supported, 'root_children': 3, **control.counts}

    left, price = worlds[-1]
    right, same_price = worlds[1]
    assert left.finished == right.finished and price == same_price == (92, 102)
    assert left.counts == right.counts and left.counts['quotes'] == 25
    for _, history, _ in left.finished:
        for probe in history:
            assert probe.graphs == (((Q(0), Q(1)),), ((Q(1), Q(0)),))
    root = left.finished[-1][1]
    assert [p.proposal for p in root] == [(99, 99), (-99, -99)]*2 + [(99, 99)]
    assert [p.raw for p in root] == [(93, 101), (-101, -93)]*2 + [(93, 101)]

    outcomes = []
    for t, expected_cross in ((3, 2), (4, 4)):
        history = root[:t]
        assert majority_return(history, 5, (0, 0)) is None
        assert certified_price([(p.raw, p.labels, p.corrected) for p in history], 5) is None
        crossed = cross_count(history, (0, 0))
        assert crossed == expected_cross
        a, b = (compatible_pair_bound(history, 0, h, 3) for h in SIDES)
        assert a[0]+b[0] > 0
        failures = {}
        first_slot = {}
        for h in SIDES:
            market, _ = worlds[h]
            failures[h] = sum(max(a-h*x for a, x in zip(market.demands, p.corrected, strict=True)) > 0
                              for p in history)
            assert failures[h] < 3
            first_slot[h] = h*market.demands[0]
        assert first_slot[1] > first_slot[-1]
        outcomes.append({'paid_children': t, 'crossing_pairs': crossed,
                         'true_failure_counts': failures, 'first_slot_bounds': first_slot,
                         'required_abstract_bounds_for_both_sides': (a, b)})
    assert original_certificate(pow2(50), price[0]) == 'feasible'
    assert original_certificate(-pow2(50), price[0]) is None
    assert left.counts['cleared_markets'] == 30 and left.counts['calibration_attempts'] == 26
    return {'cold_worlds_share_all_short_graphs': left.counts['quotes'], 'counts_per_world': dict(left.counts),
            'five_child_root': price, 'prefixes': outcomes, 'with_original_support': controls}


def check_support_extraction():
    rows = ((Q(1), Q(0), Q(1, 2), Q(-1, 2)), (Q(0), Q(1), Q(-1, 2), Q(1, 2)))
    chart = LayeredMotherChart(rows, (0, 1))
    _, _, pivots, _ = actual_reply(chart, (0,)*4)
    assert pivots == (0, 1)
    empty = fundamental_sides(rows, pivots)
    other = tuple(fundamental_sides(rows, key) for key in ((0, 2), (1, 3)))
    assert empty == (0,)*4 and any(any(signs) for signs in other)
    return {'zero_price_fundamental_labels': empty, 'labels_at_alternative_raw_bases': other}


def bounds():
    rates = {6: SIX_RATE, 5: FIVE_RATE}
    caps = {}
    for k in (6, 5):
        tree, *_ = phase_parameters(k)
        m, u = tree.fanout//2+1, 2*tree.fanout//3
        caps[k] = {'median': m, 'width': u, 'crossing_budget_per_node': (u-m)**2,
                   'crossings_for_full_node': (tree.fanout-m)**2}
    ratio = Q(24, 25)
    head = strict_quota(rates[6]*(ratio-1/rates[5]))
    quota = strict_quota(rates[6]*ratio)
    assert head/rates[6]+1/rates[5] > ratio and quota/rates[6] > ratio
    projected = {'mixed': decimal9(13+FLOW_SLACK+quota),
                 'market_bits': decimal9(14+FLOW_SLACK+head)}
    assert Q(projected['mixed']) < Q('41.173011001')
    assert Q(projected['market_bits']) < Q('41.224235988')
    return {'crossing_caps': caps, 'early_schedules': {model: schedule(model, PREFIX_RATES)['total']
                                                      for model in ('mixed', 'market_bits')},
            'twenty_four_twenty_fifths': projected,
            'reduced_quotas': {'mixed_6': decimal9(quota), 'market_bits_6': decimal9(head),
                               'market_bits_5': '1'}}


if __name__ == '__main__':
    print(json.dumps({'crossing_checks': check_crossings(), 'hard_worlds': run_hard_worlds(),
                      'support': check_support_extraction(), 'bounds': bounds()}, sort_keys=True))
