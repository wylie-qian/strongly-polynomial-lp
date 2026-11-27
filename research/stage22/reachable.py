"""Exact cold calibration, complementary certificates and gain-dependent history cuts."""

from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage15.block_intervals import dot, solve_square
from research.stage15.check_certificates import choose_on_short, reconstruct_and_verify
from research.stage16.check_basis import box_maxima
from research.stage17.real_trace import dyadic_log, pow2
from research.stage19.certificate_histories import (
    RecodedCachedCalibration, cached_certificate, make_chart, mixed_base,
)
from research.stage21.check_block_cost import PARAMS
from research.stage21.full_market import (
    CheckpointTree, best_price, experts, median, menu_gain, weighted_leaf,
)


def recover_rational(value, bits):
    """Return the exact bounded-height rational, using only comparisons on value."""
    bound = 1 << bits
    magnitude = abs(value)
    if magnitude > bound:
        return None
    scale = 4 * bound**2
    scaled = magnitude * scale
    lower, upper = 0, bound * scale + 1
    while upper - lower > 1:
        middle = (lower + upper) // 2
        if middle <= scaled:
            lower = middle
        else:
            upper = middle
    candidate = F(lower, scale).limit_denominator(bound)
    if candidate.numerator > bound or candidate.denominator * magnitude != candidate.numerator:
        return None
    return -candidate if value < 0 else candidate


def forest_chart(g, columns, bits):
    """Scale tree edges to unit modulus, then recognize exact short cycle ratios."""
    rows = len(g)
    assert all(len(row) == columns for row in g)
    neighbors = [[] for _ in range(rows + columns)]
    for i, row in enumerate(g):
        for j, value in enumerate(row):
            if value:
                neighbors[i].append((rows + j, abs(value)))
                neighbors[rows + j].append((i, abs(value)))
    scales = [None] * len(neighbors)
    for start in range(len(neighbors)):
        if scales[start] is not None:
            continue
        scales[start] = F(1)
        queue = deque([start])
        while queue:
            i = queue.popleft()
            for j, edge in neighbors[i]:
                if scales[j] is None:
                    scales[j] = F(1) / (edge * scales[i])
                    queue.append(j)
    u, v = scales[:rows], scales[rows:]
    short = []
    for i, row in enumerate(g):
        result = []
        for j, value in enumerate(row):
            entry = recover_rational(u[i] * value * v[j], bits)
            if entry is None:
                return None
            result.append(entry)
        short.append(result)
    return short, [1 / x for x in u] + v


def maximum_support(rows, dimension):
    """Small-instance exact oracle: sum the vertices of the nonnegative unit slice."""
    rank = len(rows)
    result = [F(0)] * dimension
    if not rank:
        return result
    columns = list(zip(*rows))
    normalization = [sum(row) for row in rows]
    for zeros in combinations(columns, rank - 1):
        coefficients = solve_square([normalization, *zeros], [F(1)] + [F(0)] * (rank - 1))
        if coefficients is None:
            continue
        point = [dot(c, coefficients) for c in columns]
        if min(point) >= 0:
            result = [x + y for x, y in zip(result, point)]
    divisor = max([F(1), *result])
    return [x / divisor for x in result]


def audit_certificate(g, short, diagonal):
    dimension = len(diagonal)
    original = make_chart(g)
    normalized = make_chart(short)
    short_x, short_y = (maximum_support(rows, dimension) for rows in normalized)
    assert min(x + y for x, y in zip(short_x, short_y)) > 0
    x = [z / d for z, d in zip(short_x, diagonal)]
    y = [z * d for z, d in zip(short_y, diagonal)]
    assert min(x + y) >= 0 and all(a * b == 0 for a, b in zip(x, y))
    assert all(dot(x, row) == 0 for row in original[1])
    assert all(dot(y, row) == 0 for row in original[0])
    return tuple(1 if a else -1 for a in x)


def check_ordinary():
    instances = {
        'optimal': [[2, 1, 0, 6], [0, 0, 7, 0], [4, 2, 0, 12], [5, 3, 0, 0]],
        'infeasible': [[2, -3, 1], [4, -6, 3], [0, 0, 0]],
        'unbounded': [[2, -3, 5], [4, -6, 10], [-7, 0, 0]],
    }
    for status, base in instances.items():
        g = [[x * pow2(185 * i - 203 * j) * F(7 + i, 11 + j)
              for j, x in enumerate(row)] for i, row in enumerate(base)]
        short, diagonal = forest_chart(g, len(g[0]), 16)
        rows = [1 / x for x in diagonal[:len(g)]]
        cols = diagonal[len(g):]
        choice = choose_on_short(short)
        assert choice.status == status
        witness = reconstruct_and_verify(short, choice)
        if status == 'infeasible':
            answer = (tuple(cols[-1] * u * y for u, y in zip(rows, witness[0])),)
        else:
            x = tuple(v * z / cols[-1] for v, z in zip(cols, witness[0]))
            if status == 'unbounded':
                direction = tuple(rows[-1] * v * z for v, z in zip(cols, witness[1]))
                answer = x, direction
            else:
                dual = tuple(u * y / rows[-1] for u, y in zip(rows, witness[1]))
                slack = tuple(s / (rows[-1] * v) for s, v in zip(witness[2], cols))
                answer = x, dual, slack
        assert answer == reconstruct_and_verify(g, choice)
    return tuple(instances)


def check_cold():
    for bits in range(1, 5):
        bound = 1 << bits
        for numerator, denominator in product(range(-bound - 1, bound + 2),
                                              range(1, 2 * bound + 2)):
            x = F(numerator, denominator)
            accepted = abs(x.numerator) <= bound and x.denominator <= bound
            assert recover_rational(x, bits) == (x if accepted else None)
    # A disconnected support, an isolated column and non-dyadic entries.
    sample = [[F(9, 11), 0, 0, 0], [F(-2, 7), F(-3, 5), 0, 0], [0, 0, F(5, 3), 0]]
    sample_short, diagonal = forest_chart(sample, 4, 1)
    signs = audit_certificate(sample, sample_short, diagonal)
    assert set(signs) == {-1, 1}
    assert forest_chart([[F(1), F(1)], [F(1), pow2(-150)]], 2, 16) is None

    n, rank = 8, 4
    base = mixed_base()
    row_exponents = (0, 0, 90, 90)
    column_exponents = (0, 95, 190, 285)
    g = [[value * pow2(-row_exponents[i] - column_exponents[j])
          for j, value in enumerate(row)] for i, row in enumerate(base)]
    positive, negative = make_chart(g)
    calibration = RecodedCachedCalibration(positive, negative, n)
    cold, pivots, _ = calibration.terminal_chart((0,) * n)
    assert pivots == tuple(range(rank)) + tuple(range(n + rank, 2 * n))
    assert cached_certificate(calibration.original_cache, 0, {1: negative, -1: positive}) is None
    originals = [record['row'] for record in calibration.original_cache
                 if record['side'] == 1 and record['kind'] == 'terminal_basis']
    recovered = [[value / row[i] for value in row[rank:]] for i, row in enumerate(originals)]
    assert recovered == g
    dropped = sum(not cold[i][rank + j] for i, j in product(range(rank), repeat=2))
    assert dropped > 0
    short, diagonal = forest_chart(recovered, n - rank, 24)
    assert short == forest_chart(base, n - rank, 24)[0]
    assert audit_certificate(g, short, diagonal) == (1,) * n
    height = max(max(abs(x.numerator), x.denominator).bit_length() for row in short for x in row)
    widths = [max(dyadic_log(abs(x)) for x in row) - min(dyadic_log(abs(x)) for x in row)
              for row in g]
    assert min(widths) > calibration.cutoff
    return dict(dimension=n, rank=rank, cold_price=(0,) * n, restarts=calibration.restarts,
                zeroed_true_entries=dropped, cutoff=calibration.cutoff, row_widths=widths,
                short_height_bits=height, positive_support=n, subsequent_prices=0)


def payoff_from_cross_comparisons(options):
    """Test only comparisons crossing each payoff cut. All ties take the worse payoff."""
    for target in (1, 0):
        lower = [score for score, gain in options if gain < target]
        if any(all(score > other for other in lower) for score, gain in options if gain >= target):
            return target
    return -1


class HistoryCuts:
    def __init__(self, dimensions, slots):
        self.dimensions, self.slots = dimensions, slots
        self.cross, self.full = defaultdict(set), defaultdict(set)

    def install(self, path, price, feedback):
        for h in (-1, 1):
            for indices in product(range(self.dimensions), repeat=self.slots):
                gains = (0, *(h * feedback[j] for j in indices))
                pivots = [None, *product(range(len(path)), range(self.dimensions))]
                for pivot in pivots:
                    anchor = 0 if pivot is None else path[pivot[0]][pivot[1]]
                    shifts = (0, *(h * (price[j] - anchor) for j in indices))
                    for i, j in combinations(range(len(shifts)), 2):
                        key = h, indices, pivot, i, j
                        value = shifts[i] - shifts[j]
                        self.full[key].add(value)
                        if gains[i] != gains[j]:
                            self.cross[key].add(value)


def check_path(case):
    arity, depth = 3, 2
    pars, fee = PARAMS[arity], F(1, 2**60)
    if case in ('negative_ray', 'positive_ray'):
        n, fan = 2, (5, 5)
        sign = 1 if case == 'positive_ray' else -1
        market = CheckpointTree(sign, depth, {0: arity}, fan[0], fan[1], fee=fee)
        pool, unit, boosts, label_at = market.pools[arity], market.units[arity], market.boosts, market.label
    else:
        n, fan = 3, (7, 7)
        g = ([[F(-1, 16)], [F(1, 32)]] if case == 'mixed_rank_two'
             else [[F(1, 8), F(1, 64)]])
        positive, negative = make_chart(g)
        rank = len(g)
        calibration = RecodedCachedCalibration(positive, negative, n)
        pool = experts(n, 1, depth, arity)
        unit, boosts = [F(e.count) for e in pool], [pars.root_boost**2] * depth

        def label_at(price):
            table, pivots, _ = calibration.terminal_chart(price)
            assert pivots == (*range(rank), *range(n + rank, 2 * n))
            positive_block = [row[:n] for row in table[:len(positive)]]
            maxima = box_maxima(positive_block, -calibration.eps, F(2))
            return tuple(1 if x >= F(1, 4) else -1 for x in maxima)

    cuts, quotes, feedbacks, counts = HistoryCuts(n, arity), Counter(), Counter(), Counter()
    classes = [0] * n

    def visit(path, funds):
        level = len(path)
        if level == depth:
            return weighted_leaf(path, boosts), funds
        outputs = []
        entry = sum(funds)
        for _ in range(fan[level]):
            quote, menus = best_price(pool, funds, path, n)
            quotes[quote] += 1
            counts['nonzero_ancestors'] += any(any(p) for p in path)
            result, returned = visit((*path, quote), [pars.c * x for x in funds])
            label = label_at(result)
            feedback = tuple((x > y) - (x < y) if x != y else z
                             for x, y, z in zip(result, quote, label))
            feedbacks[feedback] += 1
            counts['labels'] += 1
            cuts.install(path, quote, feedback)
            keys = list(zip(classes, quote, feedback))
            identifiers = {key: i for i, key in enumerate(dict.fromkeys(keys))}
            classes[:] = [identifiers[key] for key in keys]
            counts['peak_classes'] = max(counts['peak_classes'], len(identifiers))
            gains = []
            for h, menu in menus:
                best = {}
                for i, bid in menu:
                    group = classes[i]
                    if group not in best or bid > best[group][1]:
                        best[group] = i, bid
                counts['same_class_options_removed'] += len(menu) - len(best)
                options = [(b - h * quote[i], h * feedback[i]) for i, b in best.values()] + [(0, 0)]
                gain = payoff_from_cross_comparisons(options)
                assert gain == menu_gain(h, menu, quote, feedback)
                gains.append(gain)
            counts['aggregate_gain_checks'] += len(gains)
            assert sum(w * g for w, g in zip(funds, gains)) <= 0
            funds = [(1 - pars.c) * w * (1 + pars.eta * (g - fee)) + back
                     for w, g, back in zip(funds, gains, returned)]
            assert min(funds) > 0 and sum(funds) <= entry
            outputs.append(result)
        return median(outputs), funds

    result, _ = visit((), unit)
    assert len(quotes) > 1 and counts['nonzero_ancestors'] > 0
    assert all(values <= cuts.full[key] for key, values in cuts.cross.items())
    full, cross = sum(map(len, cuts.full.values())), sum(map(len, cuts.cross.values()))
    assert cross < full
    if case in ('mixed_rank_two', 'separating_ray'):
        assert any(len(set(v)) > 1 for v in feedbacks)
        assert counts['peak_classes'] >= 2
        if case == 'separating_ray':
            assert counts['peak_classes'] == arity
    else:
        assert counts['peak_classes'] == 1
    return dict(case=case, result=result, prices=dict(quotes), feedback=dict(feedbacks), all_thresholds=full,
                cross_thresholds=cross, max_cross_per_direction=max(map(len, cuts.cross.values())),
                **dict(counts))


if __name__ == '__main__':
    print('cold', check_cold(), flush=True)
    print('ordinary LP', check_ordinary(), flush=True)
    for case in ('negative_ray', 'positive_ray', 'mixed_rank_two', 'separating_ray'):
        print('reachable', check_path(case), flush=True)
