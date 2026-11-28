"""Test how many coordinates are needed to explain only the observed wrong labels."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path
from random import Random
import sys
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from research.stage32 import early
from research.stage33.guard import extra_real_return
from research.stage31.decoder import LayeredMotherChart


def witness_sets(h, demand, quotes, width=2):
    """Each retained wrong label needs one h-labelled, strictly higher residual."""
    rows = []
    for price, labels in quotes:
        score = {i: a-h*price[i] for i, a in demand.items()}
        for i in demand:
            if labels[i] != h:
                other = frozenset(j for j in demand if labels[j] == h and score[i]+width < score[j])
                if not other:
                    raise ValueError("the proposed demand is incompatible with an observed quote")
                rows.append((i, other))
    return rows


def compatible(h, demand, support, quotes, width=2):
    for price, label in quotes:
        scores = {i: demand[i]-h*price[i] for i in support}
        if any(label[i] != h and v+width >= max(scores.values()) for i,v in scores.items()):
            return False
    return True


def hit_all(rows, target):
    # Aim at all rows, including those a smaller self-consistent support may omit.
    support = {target}
    uncovered = [neighbors for _,neighbors in rows if target not in neighbors]
    while uncovered:
        counts = Counter(j for row in uncovered for j in row)
        selected = min(counts, key=lambda j: (-counts[j],j))
        support.add(selected)
        uncovered = [row for row in uncovered if selected not in row]
    return support


def minimum_local(rows, demand, target):
    choices = sorted(demand.keys()-{target})
    for size in range(len(choices)+1):
        for group in combinations(choices,size):
            support = {target,*group}
            if all(i not in support or bool(support & neighbors) for i,neighbors in rows):
                return support
    raise AssertionError("the full true support is always an eligible closure")


def inspect(h, demand, target, quotes):
    rows = witness_sets(h,demand,quotes)
    support = hit_all(rows,target)
    local = minimum_local(rows,demand,target)
    assert compatible(h,demand,support,quotes) and compatible(h,demand,local,quotes)
    return {'true_support': len(demand), 'target': target, 'calibrations': len(quotes),
            'wrong_slot_quotes': len(rows), 'hitting_support': sorted(support),
            'smallest_compatible_support': sorted(local)}


def separate_every_slot(n):
    chart = LayeredMotherChart((tuple(Q(1) for _ in range(n)),),(0,))
    height = 16 + n.bit_length()
    transcript = []
    for j in range(n):
        price = tuple(-height if i == j else 0 for i in range(n))
        labels, _ = early.soft_labels(chart,price)
        assert labels == tuple(1 if i == j else -1 for i in range(n))
        transcript.append((price,labels))
    assert not chart.learned
    case = inspect(1,dict.fromkeys(range(n),1),0,transcript)
    assert len(case['smallest_compatible_support']) == n
    return case


def checks():
    cold = []
    for h in (-1,1):
        transcript = []
        original = early.soft_labels
        def measured(chart, p):
            result = original(chart,p)
            assert not chart.learned
            transcript.append((p,result[0]))
            return result
        with patch.object(early,'soft_labels',measured):
            tree = early.cold_tree(h,True)
        assert len(transcript) == tree['quotes']
        cold.append({'side': h, 'original_certificate': tree['certificate'],
                     'covers': [inspect(h,{0:2,1:2},i,transcript) for i in (0,1)]})
    rank_two = extra_real_return()
    examples = [inspect(c['side'],dict.fromkeys(c['support'],1),i,rank_two['raw_and_labels'])
                for c in rank_two['original_circuit_payments'] for i in c['support']]
    rng = Random(33017)
    tested = 0
    for n in range(2,9):
        h = rng.choice((-1,1))
        demand = {i:rng.randint(1,8) for i in range(n)}
        quotes = []
        for _ in range(10):
            p = [rng.randint(-8,8) for i in demand]
            top = max(a-h*p[i] for i,a in demand.items())
            z = [h if a-h*p[i]+2 >= top else rng.choice((-1,1)) for i,a in demand.items()]
            quotes.append((p,z))
        rows = witness_sets(h,demand,quotes)
        for size in range(1,n+1):
            for group in combinations(demand,size):
                selected = set(group)
                via_rows = all(i not in selected or bool(selected & good) for i,good in rows)
                assert via_rows == compatible(h,demand,selected,quotes)
                tested += 1
        # An explicit fractional hitting certificate, uniform on the true support.
        if rows:
            least = min(len(row) for _,row in rows)
            budget = Q(n,least)
            assert all(sum(Q(1,least) for j in good)>=1 for _,good in rows)
            left = [good for _,good in rows]
            while left:
                counts = Counter(j for row in left for j in row)
                choice = max(counts,key=counts.get)
                assert budget*counts[choice] >= len(left)
                left = [good for good in left if choice not in good]
    return {'actual_cold_trees':cold, 'rank_two_calibration':examples,
            'prescribed_single_winner_prefixes':[separate_every_slot(n) for n in (2,4,6)],
            'all_subsets_tested':tested}


if __name__ == '__main__':
    print(json.dumps(checks(),sort_keys=True))
