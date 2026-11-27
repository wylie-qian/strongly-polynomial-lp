"""Exact checks for recursive cash tails and slightly smaller regular fanouts."""

from dataclasses import replace
from fractions import Fraction as Q
from math import ceil
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import Expert, median, menu_gain
from research.stage24.cold import ExchangeCalibration
from research.stage25.calibration import exact_labels
from research.stage25.charge import FEE as PROOF_FEE, TREES, certify, log_bounds
from research.stage26.tree import FANOUT, slot_weights, transfer_parameters


PARAMS = TREES[7]
SUPPORT = 1500
DIMENSION = SUPPORT + 1
DEPTH = 19
PARENT = 10
ANCHOR_GAP = 6
FEE = Q(1, 2**61)


def prescribed_prices():
    """Construct one legal prefix, then freeze one quote for each level."""
    boost, normalizer, density, *_ = transfer_parameters()
    growth = PARAMS.boost_root / normalizer
    assert growth**(DEPTH - 2) <= 2*DIMENSION < growth**DEPTH
    assert boost == PARAMS.boost_root**2
    child_depth = DEPTH - PARENT - 1
    low_ancestors = (DEPTH + 1)//2 - (child_depth - 1)
    assert low_ancestors == 3 and child_depth == 8
    exceptional = SUPPORT - 1
    index = tuple(range(SUPPORT))
    current = (Q(1, SUPPORT),)*SUPPORT
    prices = []
    for level in range(PARENT):
        scores = [1]*SUPPORT
        if level:
            if level >= PARENT - low_ancestors:
                scores[exceptional] = 1 + ANCHOR_GAP
            promoted = current[exceptional] if scores[exceptional] > 1 else Q(0)
            assert promoted <= PARAMS.delta
            for i in sorted(index[:-1], key=lambda k: (current[k], k)):
                if promoted + current[i] > PARAMS.delta:
                    break
                scores[i] = 2
                promoted += current[i]
            assert sum(current[i] for i in index if scores[i] > 1) <= PARAMS.delta
        else:
            assert all(score == 1 for score in scores)
        order = sorted(index, key=lambda i: (-scores[i], i))
        current, _ = slot_weights(current, order)
        prices.append(tuple(1 - d for d in scores) + (0,))

    # The first part of the parent band consists of complete atoms. The
    # remainder, possibly a partial atom, belongs to the other class.
    band = 0
    band_mass = Q(0)
    for i in index[:-1]:
        if band_mass + current[i] > PARAMS.delta:
            break
        band_mass += current[i]
        band += 1
    child, _ = slot_weights(current, index)
    assert 0 < band < exceptional
    assert sum(child[:band]) == density*band_mass > Q(7, 20)
    assert all(child[i] == density*current[i] for i in range(band))

    zero = (0,)*DIMENSION
    prices.append(zero)
    inside = (1,)*band + (0,)*(exceptional-band) + (-ANCHOR_GAP, 0)
    prices.extend([inside]*(child_depth - 1))
    prices.append(zero)
    returned = (0,)*exceptional + (-ANCHOR_GAP, 0)
    assert len(prices) == DEPTH
    assert tuple(sorted(column)[DEPTH//2] for column in zip(*prices)) == returned
    assert max(1-y for y in prices[PARENT][:-1]) == 1
    assert max(1-x for x in returned[:-1]) == 1 + ANCHOR_GAP
    return band, band_mass, sum(child[:band]), prices, returned


def real_labels():
    """Run the exact calibration on a small copy of the same column types."""
    # The two rows are the principal ray and a second positive ray. The last
    # coordinate forces the second coefficient to vanish on principal support.
    positive = [[Q(i != 4) for i in range(5)],
                [Q(i in (0, 1, 4)) for i in range(5)]]
    negative = [[Q(x) for x in row] for row in ((1, 0, 0, -1, -1),
                                               (0, 1, 0, -1, -1),
                                               (0, 0, 1, -1, 0))]
    assert all(sum(a*b for a,b in zip(w,u)) == 0 for w in negative for u in positive)
    assert all(sum(bool(x) for x in row) for row in negative)
    reply = (0, 0, 0, -ANCHOR_GAP, 0)
    oracle = ExchangeCalibration(positive, negative, len(reply))
    table, pivots, *_ = oracle.terminal_chart(reply)
    labels = exact_labels([row[:len(reply)] for row in table[:2]], pivots[:2], oracle.eps)
    assert labels == (1, 1, -1, 1, 1)

    # All four large-family column types, with the Q and extra columns as the
    # basis. Replacing the extra column by a high column does not change these
    # directional possibilities, as the explicit chart demonstrates.
    tiny = Q(1, 2**ANCHOR_GAP)
    canonical = [[tiny, tiny, 1, 0], [1, 0, 0, 1]]
    alternative = [[0, tiny, 1, -tiny], [1, 0, 0, 1]]
    for chart, basis in ((canonical, (2,3)), (alternative, (2,0))):
        assert exact_labels(chart, basis, oracle.eps) == (1, -1, 1, 1)
    return labels


def exact_market_replay(labels):
    """Check real minimizing quotes and refunds on a small weighted tree."""
    n = len(labels)
    zeros = (0,)*n
    result = (0, 0, 0, -ANCHOR_GAP, 0)
    middle = (1, 1, 0, -ANCHOR_GAP, 0)
    prices = (zeros, result, middle, middle, zeros)
    fans = (1, 1, 3, 3, 1)
    assert median(prices) == result

    pool = [Expert(1, (1,)*n, None, 1), Expert(1, (1, None, None, None, None), (2,0,1), 1),
            Expert(1, (1, None, 1, None, None), (2,0,1), 1)]
    weights = [Q(1, len(pool))]*len(pool)
    # For this finite tree the factor 2**5000 bounds the cumulative changes
    # from all primitive stakes, parks and recombinations, in either direction.
    separation = 1 << 5000
    for level, price in enumerate(prices):
        initial = separation*(1 + sum(weights))
        for i, x in enumerate(price):
            for h in (-1, 1):
                bid = h*x if not level else h*(x-prices[level - 1][i])
                guesses = (None,)*i + (bid,) + (None,)*(n-i-1)
                pivot = (level-1, i, 0) if level else None
                pool.append(Expert(h, guesses, pivot, 1))
                weights.append(initial)

    price_count = 0
    incomes = []
    invest, rate = PARAMS.c, PARAMS.eta

    def run(path, wealth):
        nonlocal price_count
        level = len(path)
        if level == len(prices):
            return median(path), wealth
        moves = []
        initial = wealth[:]
        for _ in range(fans[level]):
            menus = [e.menu(path) for e in pool]
            quotes = [(e.side, w, menu) for e,w,menu in zip(pool, wealth, menus, strict=True) if menu]
            price, value = circulation_price(quotes, n)
            assert price == prices[level]
            assert value == sum(w*max(0, *(b-h*price[i] for i,b in menu)) for h,w,menu in quotes)
            price_count += 1
            returned, payment = run((*path, price), [invest*w for w in wealth])
            assert returned == result and sum(payment) <= invest*sum(wealth)
            feedback = tuple(z if x == y else (1 if x > y else -1)
                             for z,x,y in zip(labels, returned, price, strict=True))
            gain = [menu_gain(e.side, menu, price, feedback) for e,menu in zip(pool, menus, strict=True)]
            new = [(1-invest)*w*(1+rate*(g-FEE))+w_child
                   for w,g,w_child in zip(wealth, gain, payment, strict=True)]
            assert all(w > 0 for w in new) and sum(new) <= sum(wealth)
            wealth = new
            if level == len(prices)-1:
                assert gain[:3] == [-1, 1, -1]
                incomes.append(tuple(wealth[i]/initial[i] for i in range(3)))
            moves.append(returned)
        return median(moves), wealth

    assert run((), weights)[0] == result
    assert price_count == 23 and len(incomes) == 9
    assert all(lost < 1 < won and contaminated == lost for lost,won,contaminated in incomes)
    return {'unique_optimal_prices': price_count, 'leaf_level_cash_checks': len(incomes)}


def certify_tail(child_high_mass, fanout):
    """Use exact log intervals to certify high-cash concentration."""
    _, _, density, reserve, worst, lower, _ = transfer_parameters()
    assert worst == density**8/PARAMS.decay > lower
    depth = DEPTH - PARENT - 1
    assert depth == 8
    # The first child is ordinary. Its other seven internal layers use the
    # boundary budget. This matches the stage-25 and stage-26 tree variants.
    counts = (fanout,) + (PARAMS.boundary_fanout,)*(depth - 1)
    rate, investment = PARAMS.eta, PARAMS.c
    idle = investment/(1 - investment)
    terminal_growth = 1 + (1 - investment)*rate*(1 - FEE)
    full_cash = (counts[-1]*log_bounds(terminal_growth)[0]
                 + Q(min(counts), min(counts) - 1)*log_bounds(investment)[0]
                 + log_bounds(idle)[0] - investment)
    other_cash = log_bounds(1 + rate)[1] + idle
    jackpot_mass = reserve * sum(PARAMS.decay**j for j in range(depth - 1)) * child_high_mass**8
    total_mass = 1 + reserve * sum(PARAMS.decay**j for j in range(depth))
    high_cash = jackpot_mass * full_cash
    nonhigh_cash = (total_mass - jackpot_mass)*other_cash
    tail_lower = high_cash/(high_cash + nonhigh_cash)
    assert full_cash > 0 and tail_lower > Q('.99099') > Q(18, 25)
    return {'fanout': fanout, 'child_high_mass': float(child_high_mass),
            'cash_tail_fraction_strict_lower': float(tail_lower),
            'band_to_parent_worst_density': float(worst)}


def certify_legal_tail(fanout):
    """High cash from a legal future pivot, even with the stricter light boost."""
    _, normalizer, density, reserve, worst, lower, _ = transfer_parameters()
    assert worst > lower
    preparation = 12
    main_support = int(5*density**(preparation + 2))
    high_slots = int(PARAMS.delta*main_support/density) - 1
    assert 0 < high_slots < int(PARAMS.delta*main_support)
    parent_group = (high_slots + 1)*density/main_support
    assert parent_group <= PARAMS.delta

    rare_child = density**2/main_support
    high_child = high_slots*rare_child
    rare = rare_child
    for _ in range(preparation):
        assert rare <= PARAMS.delta
        rare *= density
    high_at_activation = high_child*(1-rare)/(1-rare_child)
    assert high_at_activation > PARAMS.delta > Q(3, 8)*high_at_activation
    assert rare/normalizer > PARAMS.delta

    growth = PARAMS.boost_root/normalizer
    depth = 45
    positive_phase = 15
    assert growth**(depth-2) <= 2*(main_support+1) < growth**depth
    assert depth - positive_phase - 1 > depth//2
    assert depth - positive_phase > 7

    # True demands are one. The returned d is one on H and the exceptional
    # boosted slot, four on other ordinary slots, and nine on q.
    prior = [[Q(1), Q(1), Q(1), Q(1), Q(0)], [Q(1), Q(0), Q(0), Q(0), Q(1)]]
    orthogonal = [[Q(x) for x in row] for row in ((1, 0, 0, -1, -1),
                                                 (0, 1, 0, -1, 0),
                                                 (0, 0, 1, -1, 0))]
    returned = (0, 0, -3, -8, 0)
    oracle = ExchangeCalibration(prior, orthogonal, len(returned))
    table, pivots, *_ = oracle.terminal_chart(returned)
    labels = exact_labels([row[:len(returned)] for row in table[:2]], pivots[:2], oracle.eps)
    assert labels == (1, -1, -1, 1, 1)
    proposal = (-3, -10, -3, -3, 0)
    feedback = tuple(z if x == y else (1 if x > y else -1)
                     for z,x,y in zip(labels, returned, proposal, strict=True))
    assert feedback[:4] == (1, 1, -1, -1)
    true_bids = [1-3]*4
    for i in range(4):
        assert menu_gain(1, [(0, true_bids[0]), (i, true_bids[i])], proposal, feedback) == (
            1 if i in (0, 1) else -1)

    rate, investment = PARAMS.eta, PARAMS.c
    idle = investment/(1-investment)
    mass = 1 + reserve/(1-PARAMS.decay)
    activation_mass = reserve*PARAMS.decay**preparation
    jackpot = activation_mass*Q(3, 8)*high_child**8
    mixed_rare = activation_mass*(1-(1-rare_child)**7)
    positive_park = (1-investment)*(1+rate*(1-FEE))
    high_cash = jackpot*(fanout*log_bounds(positive_park)[0]
                         + Q(fanout, fanout-1)*log_bounds(investment)[0]
                         + log_bounds(idle)[0]-investment)
    other_cash = (1 + mixed_rare*fanout)*log_bounds(1+rate)[1] + mass*idle
    fraction = high_cash/(high_cash+other_cash)
    expected = Q('.81884') if fanout == FANOUT else Q('.87747')
    assert fraction > expected > Q(18, 25)
    return {'main_support': main_support, 'high_slots': high_slots, 'depth': depth,
            'fanout': fanout, 'filtered_tail_fraction_strict_lower': float(fraction)}


def extended_dormant_floors(params, horizon=60):
    """Find strict grid lower bounds by the same one-layer dormant recurrence."""
    resolution = 10**7
    previous = 0
    result = []
    parked = (1-params.c)*(1-params.eta*PROOF_FEE)
    for _ in range(horizon):
        log_limit = params.boundary_fanout*log_bounds(parked + params.c*Q(previous,resolution))[0]
        low, high = previous + 1, resolution
        while low < high:
            mid = (low+high)//2
            if log_bounds(Q(mid,resolution))[1] < log_limit:
                low = mid + 1
            else:
                high = mid
        candidate = low-1
        assert candidate > previous
        previous = candidate
        result.append(Q(candidate,resolution))
    return tuple(result)


def certify_general_tree():
    proposed = {7: (425123, '30.507769'), 6: (141145, '30.8201248'),
                5: (50367, '32.77456'), 4: (21903, '38.4401005')}
    rows = []
    exponents = []
    for slots, (fanout, exponent) in proposed.items():
        original = TREES[slots]
        p = replace(original, fanout=fanout, exponent=Q(exponent),
                    dormant_floors=extended_dormant_floors(original))
        epsilon, sigma, _, normal_margin, boundary_margin = certify(p)
        assert p.fanout < original.fanout and p.exponent < original.exponent
        rows.append({'slots': slots, 'fanout': fanout, 'exponent_strict_upper': exponent,
                     'regular_margin': float(normal_margin), 'boundary_margin': float(boundary_margin),
                     'epsilon': float(epsilon), 'sigma': float(sigma)})
        exponents.append(p.exponent)

    quest = exponents[0]*(1-sum(1/x for x in exponents[1:]))
    quotas = (Q((quest*10**8)//1+1, 10**8), Q(1), Q(1), Q(1))
    assert sum(q/a for q,a in zip(quotas, exponents, strict=True)) > 1
    margin = Q('.00004')
    prefix, total = Q(4), Q(89,4)
    peak = Q(81,4)
    for (slots, quota) in zip(proposed, quotas, strict=True):
        blocks = ceil((slots+1)*quota/margin)
        quote = slots+5+(slots+1)*quota/blocks
        prefix += quota
        total = max(total, 2+prefix+quote)
        peak = max(peak, quote)
    total = max(total, 2+prefix+Q('9.00001'))
    assert total < Q('45.794700018') and peak == Q('20.25')
    reported_bound = Q(ceil(total*10**8), 10**8)
    assert total <= reported_bound < Q('45.794700018')
    return {'dormant_horizon': 60, 'rows': rows,
            'stage26_cost_model_total_bound': float(reported_bound), 'worst_quote': float(peak)}


if __name__ == '__main__':
    band, parent_mass, child_mass, *_ = prescribed_prices()
    labels = real_labels()
    print(json.dumps({'high_slots': band, 'parent_high_mass': float(parent_mass),
                      'calibrated_labels_of_representative_lp': labels,
                      'miniature_exact_market': exact_market_replay(labels),
                      'tail': [certify_tail(child_mass, fanout)
                               for fanout in (FANOUT, PARAMS.fanout)],
                      'legal_tail': [certify_legal_tail(fanout)
                                     for fanout in (FANOUT, PARAMS.fanout)],
                      'general_tree': certify_general_tree()}, indent=2))
