"""Uniform markets on physical response groups, restarted when a group splits.

One virtual coordinate represents the maximum demand in one physical group.
Unlike the canonical physical market, its candidates have no physical-group
multiplicity.  A mixed reply refines the partition BEFORE any candidate
filtering; the next market starts from empty history in the refined quotient.
"""

from itertools import product
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from four_type_market import FixedTypeMarket


def group_demand(demand, target, groups):
    """Map an anchored physical demand (None means absent) to group maxima."""
    if demand[target] != 0:
        raise ValueError("the physical demand must be normalized at its anchor")
    result = [0]
    for group in groups:
        present = [demand[j] for j in group if demand[j] is not None]
        result.append(max(present) if present else None)
    return tuple(result)


def agrees(demand, price, labels, side):
    scores = {i: a - side * price[i] for i, a in enumerate(demand) if a is not None}
    top = max(scores.values())
    return all(labels[i] == side for i, value in scores.items() if value == top)


class GroupUniformSearch:
    """Single-target exact quotient market with explicit refinement restarts.

    quote() returns one integer price for every physical coordinate.
    observe(labels) records either a stable quarter-cut, a refinement restart,
    or a final side decision.  More than max_types requires a generic fallback;
    no bounded-type theorem is silently asserted for that event.
    """

    def __init__(self, dimension, radius, target=0, max_types=5):
        if dimension < 1 or radius < 1 or not 0 <= target < dimension:
            raise ValueError("invalid dimension, radius or target")
        self.dimension, self.radius, self.target = dimension, radius, target
        self.max_types = max_types
        others = tuple(j for j in range(dimension) if j != target)
        self.groups = [others] if others else []
        self.history = []
        self.phase = 1
        self.refinement_restarts = 0
        self.stable_rounds = 0
        self.records = []
        self.decision = None
        self.last_market = None
        self.last_virtual_price = None
        self.last_price = None

    def quote(self):
        if self.decision is not None:
            raise ValueError("this target is already decided")
        if self.last_price is not None:
            raise ValueError("record the pending oracle reply first")
        if len(self.groups) > self.max_types:
            raise ValueError("refinement exceeded the fixed-type budget: use generic fallback")
        if not self.groups:
            self.last_virtual_price = self.last_price = (0,)
            return self.last_price
        virtual_n = 1 + len(self.groups)
        market = FixedTypeMarket(virtual_n, self.radius, 0, self.history,
                                 max_types=self.max_types)
        virtual = market.quote()
        physical = [0] * self.dimension
        for value, group in zip(virtual[1:], self.groups):
            for j in group:
                physical[j] = value
        self.last_market, self.last_virtual_price = market, virtual
        self.last_price = tuple(physical)
        return self.last_price

    def observe(self, labels):
        labels = tuple(labels)
        if len(labels) != self.dimension or any(z not in (-1, 1) for z in labels):
            raise ValueError("one signed label per physical coordinate is required")
        if self.last_price is None:
            raise ValueError("there is no pending quote")
        before = (tuple(self.last_market.pools[s].count for s in (1, -1))
                  if self.groups else (1, 1))
        phase_weight = 4 * (2 * self.radius) ** (2 * self.max_types)
        potential_before = phase_weight ** (self.max_types - len(self.groups)) * before[0] * before[1]
        record = {
            "round": len(self.records) + 1,
            "phase": self.phase,
            "groups_before": [list(g) for g in self.groups],
            "virtual_price": list(self.last_virtual_price),
            "physical_price": list(self.last_price),
            "labels": list(labels),
            "candidate_counts_before": list(before),
            "weighted_virtual_potential_before": potential_before,
        }
        refined = []
        split_count = 0
        for group in self.groups:
            parts = [tuple(j for j in group if labels[j] == side) for side in (1, -1)]
            parts = sorted((part for part in parts if part), key=lambda part: part[0])
            refined.extend(parts)
            split_count += len(parts) - 1
        if split_count:
            # This branch intentionally does NOT call followup_counts or
            # turn a mixed group into one arbitrarily selected group label.
            old_k = len(self.groups)
            self.groups = sorted(refined, key=lambda group: group[0])
            assert len(self.groups) == old_k + split_count <= self.dimension - 1
            self.history = []
            self.refinement_restarts += 1
            self.phase += 1
            record.update({
                "event": "refine_and_restart_without_filtering",
                "groups_after": [list(g) for g in self.groups],
                "split_group_count": split_count,
                "candidate_counts_after": None,
                "pair_retention": None,
                "requires_generic_fallback": len(self.groups) > self.max_types,
            })
            if len(self.groups) <= self.max_types:
                fresh_count = (2 * self.radius) ** len(self.groups)
                record["new_phase_initial_counts"] = [fresh_count, fresh_count]
                potential_after = phase_weight ** (self.max_types - len(self.groups)) * fresh_count ** 2
            else:
                potential_after = None
        else:
            virtual_reply = (labels[self.target], *(labels[g[0]] for g in self.groups))
            after = (self.last_market.followup_counts(self.last_virtual_price, virtual_reply)
                     if self.groups else (int(labels[self.target] == 1),
                                          int(labels[self.target] == -1)))
            assert 4 * after[0] * after[1] <= before[0] * before[1]
            if not any(after):
                raise ValueError("the replies lost both witness sides")
            self.history.append((self.last_virtual_price, virtual_reply))
            self.stable_rounds += 1
            if not after[1]:
                self.decision = 1
            elif not after[0]:
                self.decision = -1
            from fractions import Fraction
            record.update({
                "event": "stable_quarter_cut" if self.decision is None else "decided",
                "virtual_labels": list(virtual_reply),
                "candidate_counts_after": list(after),
                "pair_retention": str(Fraction(after[0] * after[1], before[0] * before[1])),
                "decision": self.decision,
            })
            potential_after = phase_weight ** (self.max_types - len(self.groups)) * after[0] * after[1]
        record["weighted_virtual_potential_after"] = potential_after
        if potential_after is not None:
            assert 4 * potential_after <= potential_before
            from fractions import Fraction
            record["weighted_virtual_potential_retention"] = str(Fraction(potential_after, potential_before))
        else:
            record["weighted_virtual_potential_retention"] = None
        self.records.append(record)
        self.last_market = self.last_virtual_price = self.last_price = None
        return record


def checks():
    """Exact witness-transport checks, including ties, absences and refinements."""
    groups, target = ((1, 2), (3, 4)), 0
    checked = 0
    for tail in product((None, -1, 0, 1), repeat=4):
        physical = (0, *tail)
        virtual = group_demand(physical, target, groups)
        for q1, q2 in product((-1, 0, 1), repeat=2):
            physical_price = (0, q1, q1, q2, q2)
            virtual_price = (0, q1, q2)
            for virtual_labels in product((-1, 1), repeat=3):
                labels = (virtual_labels[0], virtual_labels[1], virtual_labels[1],
                          virtual_labels[2], virtual_labels[2])
                for side in (-1, 1):
                    assert agrees(physical, physical_price, labels, side) == agrees(
                        virtual, virtual_price, virtual_labels, side)
                    checked += 1

    search = GroupUniformSearch(5, 3, target=0, max_types=4)
    assert search.quote() == (0,) * 5
    first = search.observe((1, 1, -1, -1, -1))
    assert first["event"] == "refine_and_restart_without_filtering"
    assert first["candidate_counts_after"] is None and search.history == []
    assert search.groups == [(1,), (2, 3, 4)]
    assert search.quote() == (0,) * 5
    stable = search.observe((1, 1, -1, -1, -1))
    assert stable["candidate_counts_before"] == [36, 36]
    assert stable["event"] == "stable_quarter_cut"
    # Splitting one group must not be filtered in the old quotient market.
    search.quote()
    second = search.observe((1, 1, 1, -1, -1))
    assert second["event"] == "refine_and_restart_without_filtering"
    assert search.groups == [(1,), (2,), (3, 4)]
    assert search.history == [] and search.refinement_restarts == 2
    for side in (-1, 1):
        trivial = GroupUniformSearch(1, 1)
        assert trivial.quote() == (0,)
        trivial.observe((side,))
        assert trivial.decision == side
    return {
        "group_max_compatibility_checks": checked,
        "physical_dimension": 5,
        "virtual_dimension_after_first_refinement": 3,
        "uniform_virtual_counts_after_restart": stable["candidate_counts_before"],
        "mixed_replies_filtered_before_restart": False,
        "refinement_count_checked": search.refinement_restarts,
        "single_coordinate_cases": 2,
        "scope": "The compatibility lemma is exact for every tested tie and absence; the tests do not assert bounded type count for arbitrary LPs.",
    }


if __name__ == "__main__":
    result = checks()
    Path(__file__).with_name("group_uniform_checks.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
