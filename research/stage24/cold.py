"""Exact cold LP traces for a hypothesized false side at a fixed coordinate."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage15.block_intervals import dot
from research.stage16.check_basis import box_maxima
from research.stage17.check_matrix_progress import (
    cocircuit, nonnegative, short_proposal, verify_proposal,
)
from research.stage17.real_trace import (
    RecodedRayCalibration, add_spreads, balanced_price, dyadic_log, pow2,
)
from research.stage19.certificate_histories import RecodedCachedCalibration, Restart
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import median, menu_gain
from research.stage22.reachable import maximum_support
from research.stage23.feedback import possible_side
from research.stage23.funded import MenuGroup, nested
from research.stage23.packets import ScalarTree, signature


class ExchangeCalibration(RecodedCachedCalibration):
    # The exchange loop for the rays applies to any paired dyadic basis.
    terminal_chart = RecodedRayCalibration.terminal_chart

    def ask(self, price):
        # A restart is visible to the calling policy, including at nonzero price.
        return self.reply(price)


@dataclass(frozen=True)
class Reply:
    price: tuple
    labels: tuple
    table: tuple
    pivots: tuple
    terminal_logs: tuple
    maxima: tuple
    exchanges: int

    def record(self):
        return {"p": self.price, "z": self.labels, "basis": self.pivots,
                "maxima": self.maxima, "exchanges": self.exchanges}


class ColdLP:
    def __init__(self, positive, negative, width):
        self.n = len(positive[0])
        self.bases = {1: positive, -1: negative}
        self.width = width
        self.calibration = ExchangeCalibration(positive, negative, self.n)
        self.history = []
        self.failures = []
        self.support = {h: maximum_support(rows, self.n) for h, rows in self.bases.items()}
        self.circuit_demands = []
        for h, rows in self.bases.items():
            witness = self.support[h]
            assert min(witness) >= 0 and all(dot(witness, row) == 0 for row in self.bases[-h])
            if not rows:
                continue
            for zeros in combinations(range(self.n), len(rows) - 1):
                circuit = nonnegative(cocircuit(rows, zeros, self.n))
                if circuit is None:
                    continue
                logs = {i: dyadic_log(value) for i, value in enumerate(circuit) if value}
                assert None not in logs.values() and max(logs.values()) - min(logs.values()) <= width
                self.circuit_demands.append((h, logs))
        assert all(bool(a) != bool(b) for a, b in zip(*self.support.values(), strict=True))

    @property
    def truth(self):
        return tuple(1 if x else -1 for x in self.support[1])

    def blocks(self, table):
        rank = len(self.bases[1])
        return {1: [row[:self.n] for row in table[:rank]],
                -1: [row[self.n:] for row in table[rank:]]}

    def quote(self, price):
        try:
            table, pivots, logs, exchanges = self.calibration.terminal_chart(price)
        except Restart:
            self.failures.append(price)
            self.history.clear()
            raise
        assert all(i == v for i, v in self.calibration.proxy_pairs.items())
        blocks = self.blocks(table)
        maxima = tuple(tuple(box_maxima(block, -self.calibration.eps, F(2)))
                       if block else (F(0),) * self.n for block in blocks.values())
        assert all(min(a, b) < F(1, 4) for a, b in zip(*maxima, strict=True))
        labels = tuple(1 if x >= F(1, 4) else -1 for x in maxima[0])
        for h, demand in self.circuit_demands:
            scores = {i: a - h * price[i] for i, a in demand.items()}
            peak = max(scores.values())
            assert all(labels[i] == h for i, score in scores.items() if score == peak)
        reply = Reply(price, labels, tuple(map(tuple, table)), pivots,
                      tuple(logs[-self.n:]), maxima, exchanges)
        self.history.append(reply)
        return reply

    def zero(self):
        p = (0,) * self.n
        try:
            return self.quote(p)
        except Restart:
            return self.quote(p)

    def excludes(self, hypothesis, target):
        history = [(row.price, row.labels) for row in self.history[-6:]]
        return possible_side(history, hypothesis, self.n, self.width)[target] is None

    def certificate(self, reply, side, target):
        candidate = short_proposal(self.blocks(reply.table)[side], target, self.n)
        if candidate is None:
            return {"result": "no_short_witness"}
        witness, bad = verify_proposal(self.bases[side], candidate, target)
        if witness is None:
            return {"result": "original_minor_failed", "minor_columns": bad}
        witness = tuple(x / witness[target] for x in witness)
        assert min(witness) >= 0 and witness[target] == 1
        assert all(dot(witness, row) == 0 for row in self.bases[-side])
        return {"result": "original_witness", "side": side, "vector": witness}


def ray(sign, power, width):
    slope = sign * pow2(-power)
    return ColdLP([[F(1), slope]], [[-slope, F(1)]], width)


def price_anchor(price, target):
    return tuple(x - price[target] for x in price)


def row_price(logs, side, target, n):
    return tuple(side * (logs[i] - logs[target]) if i in logs else 0 for i in range(n))


def joint_price(rows, target, n):
    edges = {}
    add_spreads(edges, rows)
    radius, prices = balanced_price(edges, n)
    return radius, price_anchor(tuple(round(p) for p in prices), target)


def zero_clears_fresh_market():
    """Check the permitted zero-price tie at a fresh, symmetric market."""
    tree = ScalarTree(3)
    prior = tree.snapshot()
    quotes = []
    for h, slots in product((-1, 1), product(range(2), repeat=2)):
        group = MenuGroup(h, slots, None, prior)
        quotes.extend((h, w, group.menu(v, 0)) for v, w in group.quote_grid(32, tree))
    _, optimum = circulation_price(quotes, 2)
    at_zero = sum(w * max(0, *(bid for _, bid in menu)) for _, w, menu in quotes)
    assert at_zero == optimum
    return at_zero


def market_only_false_side(oracle, side, target):
    """Filter Stage 23's finite funded fixture to one side; replay whole roots."""
    assert oracle.n == 2 and oracle.truth[target] == -side
    tree, counts = ScalarTree(3), Counter()
    depth, invest, eta, fee = 3, F(1, 8), F(1, 8), F(1, 4)
    events = []
    first_exclusion = None

    def market():
        prior = tree.snapshot()
        pivots = (None, *product(range(depth), range(2)))
        counts['independent_starts'] += 1
        return [MenuGroup(side, slots, pivot, prior)
                for slots, pivot in product(product(range(2), repeat=2), pivots)]

    def visit(groups, path, fan):
        nonlocal first_exclusion
        results = []
        for _ in range(fan):
            entry = sum(sum(g.funds.values()) for g in groups)
            offsets = [g.active_offset(path) for g in groups]
            aggregate = Counter()
            for g, off in zip(groups, offsets, strict=True):
                if off is not None:
                    for v, wealth in g.quote_grid(32, tree):
                        aggregate[g.menu(v, off)] += wealth
            price, energy = circulation_price([(side, w, m) for m, w in aggregate.items()], 2)
            bids = [max(b for m in aggregate for j, b in m if j == i) for i in range(2)]
            assert energy == 0 and all(side * p >= b for p, b in zip(price, bids, strict=True))

            parked = []
            for g, offset in zip(groups, offsets, strict=True):
                menus = {}
                if offset is not None:
                    cells = g.cut_for_price(price, offset, tree)
                    menus = {v: g.menu(cells[signature(v, g.cuts)], offset) for v in g.funds}
                parked.append((g.funds.copy(), g.reference.copy(), menus))
                g.funds = {v: invest * w for v, w in g.funds.items()}
                g.reference = {v: invest * w for v, w in g.reference.items()}

            child_path = (*path, price)
            sent = sum(sum(g.funds.values()) for g in groups)
            if len(child_path) == depth:
                result = median(child_path)
            elif len(child_path) == 1:
                result = visit(market(), child_path, 3)
                counts['frozen_refunds'] += 1
                assert sum(sum(g.funds.values()) for g in groups) == sent
            else:
                result = visit(groups, child_path, 1)
                counts['funded_returns'] += 1
            assert sum(sum(g.funds.values()) for g in groups) <= sent

            reply = oracle.quote(result)
            counts['quotes'] += 1
            if first_exclusion is None and oracle.excludes(side, target):
                first_exclusion = counts['quotes']
            feedback = tuple((x > y) - (x < y) if x != y else z
                             for x, y, z in zip(result, price, reply.labels, strict=True))
            for g, off, (cash, reference, menus) in zip(groups, offsets, parked, strict=True):
                for v in g.funds:
                    gain = menu_gain(side, menus[v], price, feedback) if menus else 0
                    g.funds[v] += (1 - invest) * cash[v] * (1 + eta * (gain - fee))
                for v in g.reference:
                    gain = menu_gain(side, g.menu(v, off), price, feedback) if menus else 0
                    g.reference[v] += (1 - invest) * reference[v] * (1 + eta * (gain - fee))
                    assert g.funds[v] == g.reference[v]
                    counts['physical_balance_checks'] += 1
            assert sum(sum(g.funds.values()) for g in groups) <= entry
            events.append((len(path), price, result, reply.labels))
            results.append(result)
        return median(results)

    roots = [visit(market(), (), 1) for _ in range(3)]
    assert counts['quotes'] == 21 and counts['funded_returns'] == 9 and counts['frozen_refunds'] == 3
    assert all(side * root[target] > 0 for root in roots)
    assert first_exclusion == 1
    return {"hypothesis": side, "target": target, "true_sides": oracle.truth,
            "roots": roots, "first_false_side_exclusion": first_exclusion,
            "sequence_depth_proposal_return_labels": events, **counts}


def ray_cases():
    baselines = [nested(h) for h in (-1, 1)]
    assert all(row['attempts'] == [(1, 1)] * 3 for row in baselines)
    assert [row['feedback_values'] for row in baselines] == [[(-1, -1)], [(1, 1)]]
    (_, logs), = ray(1, 1, 1).circuit_demands
    demand = tuple(logs[i] + 1 - min(logs.values()) for i in range(2))
    assert demand == (2, 1) and 0 < baselines[1]['median'][0] < demand[0]
    return {"two_sided_baselines": baselines,
            "false_side_markets": [market_only_false_side(ray(h, 1, 1), -h, 0) for h in (-1, 1)],
            "symmetric_market_optimum_at_zero": zero_clears_fresh_market(),
            "positive_demand_example": {"true_demand": demand, "p": (1, 1), "target": 0}}


def false_anchor_quote(target, hypothesis, q):
    return tuple(0 if i == target else hypothesis * q for i in range(2))


def tight_false_market(oracle, target):
    """Choose the least signed minimizer of the exact anchored survivor market."""
    start = oracle.zero()
    hypothesis = start.labels[target]
    assert oracle.truth[target] == -hypothesis and start.labels[1 - target] == -hypothesis
    # The zero reply leaves the singleton and exactly the strict negative differences.
    differences = set(range(-oracle.width, 0))
    events = []
    power = max(max(a.values()) - min(a.values()) for _, a in oracle.circuit_demands)
    trim = oracle.calibration.cutoff
    while differences:
        proposal = max(differences)
        reply = oracle.quote(false_anchor_quote(target, hypothesis, proposal))
        same = reply.labels == start.labels
        if power + proposal > trim:
            assert same and reply.table == start.table
        events.append((reply.price, reply.labels, len(differences)))
        if oracle.excludes(hypothesis, target):
            assert reply.labels == (-hypothesis,) * 2
            break
        # At a market minimum the anchor always wins or ties. All lower
        # differences survive, and exactly the tied class has a bad winner.
        assert same
        differences.remove(proposal)
    else:
        raise AssertionError("the tight minimum was not decisive within the fixture's width")
    decisive_gap = 8 if hypothesis == 1 else 2
    assert len(events) == power - decisive_gap > power - trim - 1
    assert oracle.certificate(reply, -hypothesis, target)['result'] == 'original_witness'
    return {"target": target, "hypothesis": hypothesis, "cutoff": trim,
            "failed_quotes": oracle.failures, "first": start.record(),
            "minimum_quotes_with_identical_short_table": power - trim - 1,
            "post_zero_quotes": len(events), "sequence_p_z_previous_difference_classes": events}


def hidden_rays(power=48, width=64):
    cases = []
    zero_replies = []
    for true_side, target in ((-1, 0), (1, 1)):
        oracle = ray(true_side, power, width)
        first = oracle.zero()
        zero_replies.append(first)
        false_side = first.labels[target]
        assert false_side == -oracle.truth[target]
        false_certificate = oracle.certificate(first, false_side, target)
        assert false_certificate['result'] == 'original_minor_failed'
        assert oracle.certificate(first, -false_side, target)['result'] == 'no_short_witness'
        assert not oracle.excludes(false_side, target)

        # These are single-side anchored market minima: every hypothesis has
        # signed anchor score zero and all competitors have score at most zero.
        p = false_anchor_quote(target, false_side, width + 1)
        for _ in range(3):
            stalled = oracle.quote(p)
            assert stalled.labels == first.labels and not oracle.excludes(false_side, target)
        rows = [(h, logs) for h, logs in first.terminal_logs if h == -false_side and target in logs]
        assert len(rows) == 1
        _, logs = rows[0]
        repaired = oracle.quote(row_price(logs, -false_side, target, oracle.n))
        certificate = oracle.certificate(repaired, -false_side, target)
        assert certificate['result'] == 'original_witness' and oracle.excludes(false_side, target)
        cases.append({"power": power, "width": width, "target": target, "hypothesis": false_side,
                      "true_sides": oracle.truth, "zero_false_certificate": false_certificate,
                      "failed_quotes": oracle.failures, "sequence": [r.record() for r in oracle.history],
                      "transfer": certificate})
    first, second = zero_replies
    assert first.table == second.table and first.labels == second.labels and first.pivots == second.pivots
    assert first.terminal_logs == second.terminal_logs
    assert [case['true_sides'] for case in cases] == [(-1, -1), (1, 1)]
    return cases


def mixed_support(power=48, width=64):
    small = pow2(-power)
    positive = [[F(1), small, F(0), F(0)], [F(0), F(0), F(1), -small]]
    negative = [[-small, F(1), F(0), F(0)], [F(0), F(0), small, F(1)]]
    cases = []
    for target, false_side in ((1, -1), (2, 1)):
        oracle = ColdLP(positive, negative, width)
        first = oracle.zero()
        assert oracle.truth == (1, 1, -1, -1) and first.labels == (1, -1, 1, -1)
        assert first.labels[target] == false_side
        false_certificate = oracle.certificate(first, false_side, target)
        assert false_certificate['result'] == 'original_minor_failed'
        _, logs = next((h, logs) for h, logs in first.terminal_logs
                       if h == -false_side and target in logs)
        repaired = oracle.quote(row_price(logs, -false_side, target, oracle.n))
        cert = oracle.certificate(repaired, -false_side, target)
        assert cert['result'] == 'original_witness'
        assert repaired.labels[target] == -false_side and not oracle.excludes(false_side, target)
        # The wrong-side model can use a rival from the other block.
        rival = 3 if false_side == -1 else 0
        wrong = {target: 0, rival: 1}
        for reply in oracle.history:
            scores = {i: a - false_side * reply.price[i] for i, a in wrong.items()}
            assert scores[rival] > scores[target] and reply.labels[rival] == false_side
        cases.append({"target": target, "hypothesis": false_side, "true_sides": oracle.truth,
                      "failed_quotes": oracle.failures, "sequence": [r.record() for r in oracle.history],
                      "zero_false_certificate": false_certificate, "transfer": cert,
                      "surviving_false_model": wrong})
    return cases


def joint_rows(power=48, width=64):
    small = pow2(-power)
    positive = [[F(1), F(0), -small, small], [F(0), F(1), 2 * small, -small]]
    negative = [[small, -2 * small, F(1), F(0)], [-small, small, F(0), F(1)]]
    cases = []
    # Make the same geometry occur on the positive and negative requested sides.
    for side, bases in ((1, (positive, negative)), (-1, (negative, positive))):
        oracle = ColdLP(*bases, width)
        target = 2
        start = oracle.zero()
        hypothesis = start.labels[target]
        assert oracle.truth == (side,) * 4 and hypothesis == -side
        desired = -hypothesis
        original = oracle.certificate(start, hypothesis, target)
        assert original['result'] == 'original_minor_failed'
        rows = tuple((h, logs) for h, logs in start.terminal_logs if h == desired)
        singles = []
        for _, logs in rows:
            single = oracle.quote(row_price(logs, desired, target, oracle.n))
            result = oracle.certificate(single, desired, target)
            assert result['result'] != 'original_witness'
            singles.append(result)
        radius, proposal = joint_price(rows, target, oracle.n)
        assert radius == F(1, 2)
        final = oracle.quote(proposal)
        certificate = oracle.certificate(final, desired, target)
        assert certificate['result'] == 'original_witness' and oracle.excludes(hypothesis, target)
        cases.append({"target": target, "hypothesis": hypothesis, "true_sides": oracle.truth,
                      "failed_quotes": oracle.failures, "sequence": [r.record() for r in oracle.history],
                      "zero_false_certificate": original, "single_row_transfers": singles,
                      "joint_pre_rounding_radius": radius, "joint_transfer": certificate})
    return cases


def run():
    return {"rays": ray_cases(), "cold_collision_and_stall": hidden_rays(),
            "tight_anchored_minima": [tight_false_market(ray(h, 48, 64), t) for h, t in ((-1, 0), (1, 1))],
            "mixed_support": mixed_support(), "joint_rows": joint_rows()}


if __name__ == '__main__':
    print(json.dumps(run(), default=str, sort_keys=True))
