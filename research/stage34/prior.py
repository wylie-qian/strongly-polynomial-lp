"""Exact tests of a root-frozen catalogue mixture and a delayed real cofactor."""

from bisect import bisect_left, bisect_right
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
import json
from math import ceil, prod
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage26.basis import ShadowChart, check_chart, exact_labels
from research.stage17.real_trace import Restart, dyadic_log
from research.stage31.catalog import certificate
from research.stage32.prior import FrozenCover
from research.stage33.prior import IntervalCatalogue


@dataclass(frozen=True)
class IntegerInterval:
    lower: int
    upper: int

    @property
    def size(self):
        return self.upper-self.lower

    @property
    def active_bits(self):
        return (self.size-1).bit_length()

    def rank(self, x):
        return min(self.size, max(0, x-self.lower))

    def select(self, rank):
        assert 0 <= rank < self.size
        return self.lower+rank


class ObservedAtoms:
    def __init__(self, values):
        self.entries = tuple(sorted(values))
        self.keys = tuple(sorted(set(values)))
        self.size = len(self.entries)
        self.active_bits = (self.size-1).bit_length() if self.size else 0

    def rank(self, x):
        return bisect_left(self.entries, x)

    def select(self, rank):
        return self.entries[rank]


def cumulative(component, value):
    return component.prefix_at(component.cover.rank(value))


def weighted_select(component, target):
    assert 0 < target <= 1
    j = bisect_left(component.prefix, target)-1
    index = component.edges[j]+ceil((target-component.prefix[j])/component.rates[j])-1
    return component.cover.select(index)


class RootMixture:
    """Freeze atom entries at root entry and freeze physical leaf cuts in each block."""

    def __init__(self, base, atom_snapshot, block_cuts):
        self.base = FrozenCover(base, block_cuts)
        self.atoms = FrozenCover(atom_snapshot, block_cuts) if atom_snapshot.size else None

    def cdf(self, x):
        mass = cumulative(self.base, x)
        if self.atoms:
            mass = (mass+cumulative(self.atoms, x))/2
        return mass

    def mass(self, left, right):
        return self.cdf(right)-self.cdf(left)

    def select(self, cash):
        """First integer whose inclusive cumulative mass reaches cash."""
        assert 0 < cash <= 1
        if not self.atoms:
            return weighted_select(self.base, cash)
        keys = self.atoms.cover.keys
        lo, hi = 0, len(keys)
        while lo < hi:
            mid = (lo+hi)//2
            if self.cdf(keys[mid]+1) < cash:
                lo = mid+1
            else:
                hi = mid
        if lo == len(keys):
            return weighted_select(self.base, 2*cash-1)
        point = keys[lo]
        if self.cdf(point) < cash:
            return point
        return weighted_select(self.base, 2*cash-cumulative(self.atoms, point))


def containing_leaf(cuts, x):
    ends = sorted(cuts)
    i = bisect_right(ends, x)
    return ends[i-1], ends[i]


def check_mixture():
    rng = Random(34)
    counts = Counter()
    for _ in range(50):
        base = rng.choice((IntegerInterval(-30, 31),
                           IntervalCatalogue((1, 7, 21), ((-1, 1), (-1, 1), (-1, 1)))))
        observed = [rng.randint(-32, 32) for _ in range(rng.randrange(16))]
        block_cuts = [rng.randint(-34, 34) for _ in range(12)]
        mixture = RootMixture(base, ObservedAtoms(observed), block_cuts)
        points = sorted(set(observed).union(base.select(i) for i in range(base.size)))
        mass = [mixture.mass(x, x+1) for x in points]
        assert sum(mass) == 1 and all(w > 0 for w in mass)
        thresholds = {F(i, 23) for i in range(1, 24)}
        thresholds.update(sum(mass[:i]) for i in range(1, len(mass)+1))
        for target in thresholds:
            direct = next(x for i, x in enumerate(points) if sum(mass[:i+1]) >= target)
            assert mixture.select(target) == direct
            counts['exact_inverse_cdf'] += 1

    high = 1 << 4096
    base = IntervalCatalogue((1, high), ((0, 41), (2, 9)))
    observed = ObservedAtoms((4*high+8, 4*high+8, -high, high+1, 12*high+5))
    prior = RootMixture(base, observed, (-high, 0, 2*high+11, 6*high+10))
    for target in (F(i, 91) for i in range(1, 92)):
        x = prior.select(target)
        assert prior.cdf(x) < target <= prior.cdf(x+1)
        counts['wide_inverse_cdf'] += 1
    return dict(counts)


def check_frozen_loss():
    rng = Random(340)
    counts = Counter()
    for _ in range(60):
        v = rng.randrange(64)
        base = IntegerInterval(0, 64)
        atoms, cuts = [rng.randrange(64) for _ in range(6)], {0, 64}
        birth = rng.randrange(1, 8) if v not in atoms else 0
        loss, charged, first_length, pre_birth_length = F(1), F(1), None, 64
        for j in range(8):
            atom_snapshot = ObservedAtoms(atoms)
            if j == birth:
                first_length = containing_leaf(cuts, v)[1]-containing_leaf(cuts, v)[0]
                assert loss == F(64, first_length)
            if j+1 == birth:
                l, h = containing_leaf(cuts, v)
                pre_birth_length = h-l
                atoms.append(v)
            atoms.append((v+rng.randrange(1, 64)) % 64)
            for _ in range(3):
                current = RootMixture(base, atom_snapshot, cuts)
                old = containing_leaf(cuts, v)
                cuts.update((rng.randrange(64), rng.randrange(1, 65)))
                leaf = containing_leaf(cuts, v)
                if j < birth:
                    old_len, length = old[1]-old[0], leaf[1]-leaf[0]
                    assert current.mass(*leaf) >= F(length, 4*(len(current.base.edges)-1)*old_len)
                    loss *= F(old_len, length)
                    if j+1 < birth:
                        charged *= F(old_len, length)
                    counts['unseen_steps'] += 1
                else:
                    assert current.mass(*leaf) >= F(1, 4*(len(current.atoms.edges)-1)*atom_snapshot.size)
                    counts['observed_steps'] += 1
        assert first_length is not None and loss == F(64, first_length)
        assert charged == F(64, pre_birth_length)
        counts['handoff_checks'] += 1
    return dict(counts)


class DirectGridChart(ShadowChart):
    """The all-small decoder for this rational fixture, keeping true raw scaling."""

    def __init__(self, rows, basis, bound):
        super().__init__(rows, basis)
        self.bound = bound

    def batch(self, rows):
        keys = dict.fromkeys([self.reference_key, *(k for row in rows for k, _ in row.values())])
        for key in keys:
            if key in self.decoded:
                continue
            magnitude = abs(self.raw[key])
            value = dyadic_log(magnitude)
            if value is None:
                # ln(1+y) <= y and ln(2) > 1/2 give 0 < q*log2(1+y) < 1/2.
                assert 1 < magnitude < 1+F(1, 4*self.q)
                value = 0
            if abs(value) > len(self.learned)*self.bound+3:
                self.learned.append(key)
                self.decoded[key] = F(value)
                self.stored_triangle = None
                raise Restart
            self.decoded[key] = F(value)


def scaffold_values(chart, prefix):
    remainder = [i for i in range(chart.n) if i not in prefix]
    rows = [chart.cofactor_row((*prefix, i), chart.rank) for i in remainder]
    chart.batch(rows)
    atoms = set()
    for row in rows:
        votes = [chart.decoded[key]//1 for key, _ in row.values()]
        atoms.update(a-b for a in votes for b in votes)
    return atoms, len(rows)


def delayed_real_trace():
    anchor = 1 << 17
    width = 1 << 11
    target = anchor//4+width//2
    tiny, eps = F(1, 1 << anchor), F(1, 1 << target)
    rows = ((1, tiny, 0, 0, 0, 0, 0),
            (0, 0, 1, 0, -1, 1, 1+eps),
            (0, 0, 0, 1, 1, -1, -1))
    chart = DirectGridChart(rows, (0, 2, 3), bound=anchor)
    zero = (0,)*7
    try:
        chart.reply(zero)
    except Restart:
        assert chart.learned == [(1, 2, 3)] and chart.decoded[chart.learned[0]] == -anchor
    else:
        raise AssertionError('expected filler learning')
    radius = 4*anchor
    first = chart.reply(zero)
    check_chart(chart, first, chart.scales)
    hidden = (0, 4, 6)
    gap = chart.spec.cutoff+8
    assert 2*gap+4 < width
    cuts = {-2*radius, 2*radius+1}
    restricted = [anchor//4]
    step = anchor//4
    while step >= width:
        restricted.append(anchor//4+step)
        step //= 2
    early_labels = set()
    root_depth_factor = F(1)
    for threshold in restricted:
        price = (0, 0, 0, threshold, 0, 0, 0)
        old = containing_leaf(cuts, target)
        reply = chart.reply(price)
        check_chart(chart, reply, chart.scales)
        labels = exact_labels(reply[0], reply[2], chart.eps)
        early_labels.add(labels)
        assert hidden not in chart.decoded and set(chart.decoded.values()) == {-anchor, 0}
        cuts.update(h*(p-q)+j for p in price for q in price for h in (-1, 1) for j in (0, 1))
        leaf = containing_leaf(cuts, target)
        root_depth_factor *= F(old[1]-old[0], leaf[1]-leaf[0])
    assert len(early_labels) == 1
    assert abs(chart.raw[(0, 3, 6)])-1 == eps
    observed = {v//1 for v in chart.decoded.values()}
    low, high = target-gap, target+gap
    final_labels = []
    for d, expected in ((low, (1, -1)), (high, (-1, 1))):
        quote = (0, 0, radius, d, 0, 0, 0)
        reply = chart.reply(quote)
        check_chart(chart, reply, chart.scales)
        check_chart(chart, reply, tuple(F(2)**(-p) for p in quote))
        labels = exact_labels(reply[0], reply[2], chart.eps)
        final_labels.append(labels)
        assert (labels[3], labels[6]) == expected
        assert chart.decoded[hidden] == -target
    assert len(chart.learned) == 1
    possible = tuple(range(low+3, high-2))
    leaf = containing_leaf(cuts, target)
    assert all(leaf[0] <= d < leaf[1] for d in possible)
    assert root_depth_factor == F(4*radius+1, leaf[1]-leaf[0])
    assert all(d % width for d in possible)
    bias = 2*anchor
    atoms = ObservedAtoms({bias+v for v in observed}.union(u-v for u in observed for v in observed))
    prior = RootMixture(IntegerInterval(-2*radius, 2*radius+1), atoms, cuts)
    assert all(atoms.rank(d) == atoms.rank(d+1) for d in possible)
    assert prior.mass(low+3, high-2) > 0
    result = certificate([[-1, 0], [-tiny, 0], [0, -1], [0, 1], [0, -1], [0, -1-eps]],
                         [0, 0, 0, 1, -1, -1], 2, 32)
    assert result.side == 1 and result.certificate == (0, 1)

    ahead = DirectGridChart(rows, (0, 2, 3), bound=anchor)
    try:
        ahead.reply(zero)
    except Restart:
        check_chart(ahead, ahead.reply(zero), ahead.scales)
    else:
        raise AssertionError('the replay should also learn the filler')
    assert hidden not in ahead.decoded
    atoms, probed = scaffold_values(ahead, (0,))
    assert ahead.decoded[hidden] == -target and target in atoms and len(ahead.learned) == 1
    return {'actual_successes': len(restricted)+3, 'undiscovered_cut_quotes': len(restricted),
            'direct_chart_state_values': [-anchor, 0], 'seen_terminal_hidden': True,
            'depth_ratio': str(root_depth_factor), 'required_band': [possible[0], possible[-1]],
            'same_early_labels': len(early_labels), 'required_width': len(possible),
            'final_labels': final_labels, 'lookahead_rows': probed, 'lookahead_first_success': True}


if __name__ == '__main__':
    print(json.dumps({'mixture': check_mixture(), 'root_freezes': check_frozen_loss(),
                      'real_cold_trace': delayed_real_trace()}, sort_keys=True))
