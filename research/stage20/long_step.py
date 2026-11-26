"""Exact integer line search following a certified market descent direction.

The line search accepts only a convex integer-sequence value oracle.  Its
O(log L) calls do not enumerate a length-L segment.  The outer candidate-market
driver is a research implementation with an explicit iteration cap: no uniform
bound on the number of long steps or general-history counting cost is claimed.
Candidate enumeration belongs only to the independent finite test harness.
"""

from fractions import Fraction as F
import json
from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'research/stage19'))
from submodular_certificate import (
    anchored_direction, certify_or_descend, energy, market_oracle,
    pool_after_history, rational_data, winners,
)


def convex_integer_line_minimum(value, limit):
    """Leftmost minimizer on integers 0,...,limit by monotone differences.

    The contract is that value(k+1)-value(k) is nondecreasing; this follows
    from convexity for the market line functions.  No convexity test over
    the whole segment is performed by this algorithm.
    """
    if type(limit) is not int or limit < 0:
        raise ValueError('nonnegative explicit integer line bound required')
    cache = {}
    differences = 0

    def read(k):
        if k not in cache:
            cache[k] = value(k)
        return cache[k]

    low, high = 0, limit
    while low < high:
        mid = (low + high) // 2
        delta = read(mid + 1) - read(mid)
        differences += 1
        if delta < 0:
            low = mid + 1
        else:
            high = mid
    chosen = low
    result_value = read(chosen)
    assert differences <= (limit + 1).bit_length()
    assert len(cache) <= 2 * differences + 1
    return {
        'step': chosen, 'value': result_value,
        'value_calls': len(cache), 'difference_queries': differences,
        'line_bound_bits': max(1, limit.bit_length()),
    }


def propose_with_long_steps(plus, minus, price, bound, max_steps=100):
    """Fixed-pool certifier plus exact lines; max_steps is not a theorem."""
    n = len(price)
    price = tuple(price)
    if type(bound) is not int or bound < 0:
        raise ValueError('nonnegative integer demand-box bound required')
    if type(max_steps) is not int or max_steps < 0:
        raise ValueError('nonnegative integer iteration cap required')
    if not n or any(type(p) is not int for p in price):
        raise ValueError('nonempty integer price vector required')
    if not plus or not minus:
        raise ValueError('both candidate pools must be nonempty')
    if any(len(word) != n or any(a is not None and type(a) is not int for a in word)
           for pool in (plus, minus) for word in pool):
        raise ValueError('candidate words must be integer-or-absent and match the price dimension')
    if price[0] != 0 or any(abs(p) > bound for p in price):
        raise ValueError('anchor-zero price must be in the supplied box')
    if any(word[0] != 0 for pool in (plus, minus) for word in pool):
        raise ValueError('every candidate must contain the zero-demand anchor')
    if any(abs(a) > bound for pool in (plus, minus) for word in pool
           for a in word if a is not None):
        raise ValueError('box must contain every candidate demand')
    pairs = len(plus) * len(minus)
    records = []
    for iteration in range(max_steps + 1):
        oracle, _, _ = market_oracle(plus, minus, price)
        certificate = certify_or_descend(oracle, n)
        if certificate['result'] == 'certified':
            return {
                'status': 'certified', 'price': price,
                'long_steps': len(records), 'records': records,
                'certificate_lower_bound': certificate['lower_bound'],
                'final_certificate_calls': certificate['oracle_calls'],
            }
        if iteration == max_steps:
            return {
                'status': 'iteration_cap_reached', 'price': price,
                'long_steps': len(records), 'records': records,
                'remaining_descent': certificate['queried_upper_bound'],
            }
        sign, coordinates = anchored_direction(certificate['witness_mask'], n)
        # Clipping to the demand box cannot increase this anchored market.
        # Delete blocked coordinates before choosing a common line length.
        active = tuple(i for i in coordinates if sign * price[i] < bound)
        assert active and 0 not in active
        limit = min(bound - sign * price[i] for i in active)
        active_set = set(active)  # Small coordinate indices, not scalar data.

        def shifted(step):
            return tuple(p + sign * step * int(i in active_set)
                         for i, p in enumerate(price))

        initial = energy(plus, minus, price)
        one = energy(plus, minus, shifted(1))
        assert F(one - initial, pairs) < F(-3, 8)
        line = convex_integer_line_minimum(
            lambda step: energy(plus, minus, shifted(step)), limit)
        assert line['step'] >= 1 and line['value'] <= one < initial
        new_price = shifted(line['step'])
        records.append({
            'price_before': price, 'price_after': new_price,
            'direction_sign': sign, 'coordinates': active,
            'normalized_unit_descent': F(one - initial, pairs),
            'energy_before': initial, 'energy_after': line['value'],
            'certificate_calls': certificate['oracle_calls'],
            'line': line,
        })
        price = new_price


def worst_retention(plus, minus, price):
    n = len(price)
    full = (1 << n) - 1
    wp = [winners(a, price, 1) for a in plus]
    wm = [winners(a, price, -1) for a in minus]
    return max(F(sum(not w & (full ^ mask) for w in wp) *
                 sum(not w & mask for w in wm), len(plus) * len(minus))
               for mask in range(1 << n))


def run_checks():
    rng = Random(20261127)
    sequence_cases = 0
    for length in range(1, 50):
        for _ in range(8):
            slopes = sorted(rng.randrange(-8, 9) for _ in range(length))
            values = [rng.randrange(-10, 11)]
            for slope in slopes:
                values.append(values[-1] + slope)
            result = convex_integer_line_minimum(values.__getitem__, length)
            assert result['step'] == min(range(length + 1), key=lambda k: values[k])
            sequence_cases += 1
    singleton = convex_integer_line_minimum(lambda k: 7, 0)
    assert singleton['step'] == 0 and singleton['value_calls'] == 1
    market_line_cases = 0
    for n in (2, 3, 4, 5):
        for _ in range(20):
            def word():
                return (0, *(None if rng.randrange(5) == 0 else rng.randrange(-4, 5)
                             for _ in range(n - 1)))
            plus = tuple(word() for _ in range(rng.randrange(1, 6)))
            minus = tuple(word() for _ in range(rng.randrange(1, 6)))
            price = (0, *(rng.randrange(-4, 5) for _ in range(n - 1)))
            for mask in range(1, 1 << (n - 1)):
                for sign in (-1, 1):
                    coordinates = tuple(i + 1 for i in range(n - 1) if mask & (1 << i))
                    values = [energy(plus, minus, tuple(
                        p + sign * k * int(i in coordinates) for i, p in enumerate(price)))
                        for k in range(11)]
                    delta = [b - a for a, b in zip(values, values[1:])]
                    assert delta == sorted(delta)
                    result = convex_integer_line_minimum(values.__getitem__, 10)
                    assert result['step'] == min(range(11), key=lambda k: values[k])
                    market_line_cases += 1
    large_steps = []
    for bits in (8, 40, 257, 1024):
        height = 2 ** bits
        plus, minus = ((0, height),), ((0, -height),)
        result = propose_with_long_steps(plus, minus, (0, 0), height + 1)
        assert result['status'] == 'certified' and result['long_steps'] == 1
        assert result['price'] == (0, height)
        assert worst_retention(plus, minus, result['price']) <= F(9, 16)
        large_steps.append({
            'height_bits': bits, 'unit_steps_required': height,
            'long_steps': 1,
            'line_value_calls': result['records'][0]['line']['value_calls'],
            'final_price_is_exact_height': True,
        })
    histories = []
    for n, radius in ((3, 3), (4, 2), (5, 2)):
        history = [((0,) * n, tuple(1 if i < 2 else -1 for i in range(n)))]
        plus, minus = pool_after_history(n, radius, history)
        starts = [(0,) * n, (0, -1, *((0,) * (n - 2))),
                  (0, *((radius - 1,) * (n - 1))),
                  (0, *((1 - radius,) * (n - 1)))]
        for start in starts:
            result = propose_with_long_steps(plus, minus, start, radius - 1)
            assert result['status'] == 'certified'
            ratio = worst_retention(plus, minus, result['price'])
            assert ratio <= F(9, 16)
            result.update({'dimension': n, 'radius': radius,
                           'candidate_counts': [len(plus), len(minus)],
                           'start': start, 'worst_pair_retention': ratio})
            histories.append(result)
    # An iteration cap must remain explicit, rather than a fabricated proof.
    stopped = propose_with_long_steps(((0, 8),), ((0, -8),), (0, 0), 9, max_steps=0)
    assert stopped['status'] == 'iteration_cap_reached'
    invalid_contracts = [
        ((), ((0, 0),), (0, 0), 2, 1),
        (((0, 0),), ((0, 0),), (), 2, 1),
        (((0, 0),), ((0, 0),), (0, F(1, 2)), 2, 1),
        (((0, F(1, 2)),), ((0, 0),), (0, 0), 2, 1),
        (((0, 0, 0),), ((0, 0),), (0, 0), 2, 1),
        (((0, 0),), ((0, 0),), (0, 0), -1, 1),
        (((0, 0),), ((0, 0),), (0, 0), 2, -1),
    ]
    for args in invalid_contracts:
        try:
            propose_with_long_steps(*args)
        except ValueError:
            pass
        else:
            raise AssertionError('invalid input contract was silently accepted')
    return rational_data({
        'scope': 'Exact O(log L) line search and finite-pool prototype; no bound on number of long steps and no general-history counting oracle.',
        'convex_sequence_cases': sequence_cases + 1,
        'market_line_cases': market_line_cases,
        'large_distance_cases': large_steps,
        'fixed_history_runs': histories,
        'iteration_cap_reported_honestly': True,
        'invalid_input_contracts_rejected': len(invalid_contracts),
        'general_total_exponent_improvement_claimed': False,
    })


if __name__ == '__main__':
    result = run_checks()
    Path(__file__).with_name('long_step_checks.json').write_text(
        json.dumps(result, ensure_ascii=False, indent=2) + '\n')
    print(json.dumps({key: value for key, value in result.items()
                      if key != 'fixed_history_runs'}, ensure_ascii=False, indent=2))
