"""Stop a funded node once earlier calibrated prices certify enough charged children."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage21.check_market_summary import circulation_price
from research.stage21.full_market import median, menu_gain, weighted_leaf
from research.stage28.cash import original_certificate
from research.stage28.threshold_audit import soft_labels
from research.stage29.pay import feedback
from research.stage31.decoder import LayeredMotherChart
from research.stage28.tree import FEE
from research.stage32.transfer import phase_parameters


def certified_price(history, fanout, width=2):
    """History stores actual calibrated child returns, labels and corrected prices."""
    needed = fanout // 2 + 1
    if len(history) < needed:
        return None
    columns = [sorted(col) for col in zip(*(s[2] for s in history), strict=True)]
    upper_vote = [col[needed-1] for col in columns]
    lower_vote = [col[-needed] for col in columns]
    if all(lo <= hi for lo, hi in zip(upper_vote, lower_vote, strict=True)):
        return tuple(upper_vote), 'ordinary'

    def check(candidate):
        unresolved = {(i, h) for i, v in enumerate(candidate) for h in (-1, 1)
                      if (v < upper_vote[i] if h == 1 else v > lower_vote[i])}
        for anchor, labels, _ in reversed(history):
            motion = [p-x for p, x in zip(candidate, anchor, strict=True)]
            lo, hi = min(motion), max(motion)
            unresolved = {(i, h) for i, h in unresolved if labels[i] == h or
                          (hi-motion[i] if h == 1 else motion[i]-lo) > width}
            if not unresolved:
                return True
        return False

    for anchor, labels, _ in reversed(history):
        candidate = tuple(upper_vote[i] if h == 1 else lower_vote[i] for i, h in enumerate(labels))
        if check(candidate):
            return candidate, 'calibrated'
        # Use common displacements within each label class, staying in the observed box.
        needed_plus = [x-anchor[i] for i, x in enumerate(upper_vote) if labels[i] == 1]
        needed_minus = [x-anchor[i] for i, x in enumerate(lower_vote) if labels[i] == -1]
        plus, minus = max(needed_plus, default=0), min(needed_minus, default=0)
        candidate = tuple(max(col[0], min(col[-1], x+(plus if h == 1 else minus)))
                          for x, h, col in zip(anchor, labels, columns, strict=True))
        if check(candidate):
            return candidate, 'calibrated'
    return None


def local_checks():
    # Test all compatible supports and thresholds on every accepted prefix in this grid.
    points = list(product(range(-1, 2), repeat=2))
    samples = [(x, z, tuple(u+v for u, v in zip(x, z)))
               for x in points for z in product((-1, 1), repeat=2)]
    totals = Counter()
    for left, right in product(samples, repeat=2):
        samples2 = (left, right)
        choice = certified_price(samples2, 3)
        if choice is None:
            totals['deferred_prefixes'] += 1
            continue
        p, method = choice
        totals[method+'_prefixes'] += 1
        for support in ((0,), (1,), (0, 1)):
            for h, a in product((-1, 1), product(range(-1, 2), repeat=len(support))):
                def residual(x):
                    return [v-h*x[i] for i, v in zip(support, a)]
                compatible = True
                for x, z, _ in samples2:
                    d = residual(x)
                    if any(z[i] != h and v >= max(d)-2 for i, v in zip(support, d)):
                        compatible = False
                        break
                if compatible:
                    value = max(residual(p))
                    maxima = [max(residual(s[2])) for s in samples2]
                    assert sum(v >= value for v in maxima) >= 2
                    totals['compatible_circuit_checks'] += 1
    assert all(totals[k] for k in ('calibrated_prefixes', 'deferred_prefixes', 'ordinary_prefixes'))
    return dict(totals)


def cold_tree(side, early):
    chart = LayeredMotherChart(((Q(1), Q(side)),), (0,))
    assert not chart.learned
    policies = {k: phase_parameters(k) for k in (5, 6)}
    fans, cut, radius = (3, 1, 3, 1), 2, 2
    guesses = tuple(product(range(2), (-radius, radius)))
    pivots = (None, *product(range(len(fans)), range(2), (-radius, radius)))
    funds = dict.fromkeys(product((-1, 1), product(guesses, repeat=2), pivots), Q(1))
    counts = Counter()
    trace = []

    def visit(wealth, path):
        level = len(path)
        if level == len(fans):
            return weighted_leaf(path, (Q(4),)*len(path)), wealth
        start = cut if level >= cut else 0
        tree, _, _, _, fees, investments = policies[5 if start else 6]
        cross = level+1 == cut
        history = []
        for j in range(fans[level]):
            offers = Counter()
            active, sent, parked, rates = {}, {}, {}, {}
            for key, w in wealth.items():
                h, slots, pivot = key
                d = 0 if pivot is None else max(0, pivot[0]-level+1)
                phase = (len(fees)-1 if pivot is None or pivot[0] < start
                         else min(len(fees)-1, max(0, level-pivot[0]-1)))
                part = investments[phase] if d == 0 else tree.investment(d)
                if cross and d:
                    part *= 1-tree.floor(d-1)
                sent[key], parked[key] = part*w, (1-part)*w
                if d == 0:
                    if pivot is None:
                        offset = level+1
                    else:
                        depth, i, guess = pivot
                        offset = guess-h*path[depth][i]+level-depth
                    active[key] = tuple((i, b-offset) for i, b in slots)
                    rates[key] = fees[phase]
                    offers[h, active[key]] += rates[key]*parked[key]
            y, _ = circulation_price([(h,w,m) for (h,m),w in offers.items()], 2)
            bound = max(abs(b) for _,m in offers for _,b in m)
            y = tuple(max(-bound, min(bound,v)) for v in y)
            if cross:
                proj = {key: (key[0],key[1][:1],key[2]) for key in sent}
                group = {}
                for child in set(proj.values()):
                    h, slots, pivot = child
                    group[child] = h, slots[0][0], None if pivot is None else pivot[:2]
                number, pool = Counter(group.values()), Counter()
                for key, amount in sent.items():
                    pool[group[proj[key]]] += amount
                child_cash = {key: pool[g]/number[g] for key,g in group.items()}
                x, child_returns = visit(child_cash, (*path,y))
                pooled_returns = Counter()
                for key, amount in child_returns.items():
                    pooled_returns[group[key]] += amount
                returned = {key: amount*pooled_returns[group[proj[key]]]/pool[group[proj[key]]]
                            for key, amount in sent.items()}
                counts['funded_cuts'] += 1
            else:
                x, returned = visit(sent, (*path,y))
            assert sum(returned.values()) <= sum(sent.values())
            labels, _ = soft_labels(chart, x)
            v = feedback(y, x, labels)
            gains = {key: menu_gain(key[0], menu, y, v) for key,menu in active.items()}
            assert sum(rates[k]*parked[k]*g for k,g in gains.items()) <= 0
            updated = {k: w*(1+rates.get(k,0)*(gains.get(k,0)-FEE))+returned[k]
                       for k,w in parked.items()}
            assert min(updated.values()) > 0 and sum(updated.values()) <= sum(wealth.values())
            wealth = updated
            corrected = tuple(p+z for p,z in zip(x,labels,strict=True))
            assert max(2-side*a for a in corrected) == max(2-side*a for a in x)-1
            history.append((x,labels,corrected))
            counts['quotes'] += 1
            counts['account_updates'] += len(wealth)
            if not early or j+1 == fans[level]:
                continue
            choice = certified_price(history, fans[level])
            if choice is not None:
                p, method = choice
                height = max(2-side*a for a in p)
                eligible = sum(max(2-side*a for a in s[2]) >= height for s in history)
                assert eligible >= fans[level]//2+1
                trace.append({'level': level, 'used': j+1, 'budget': fans[level],
                              'certificate': method, 'eligible': eligible})
                return p, wealth
        return median([s[2] for s in history]), wealth

    p, balances = visit(funds, ())
    certificate = original_certificate(side, p[0])
    assert certificate == ('feasible' if side == 1 else 'infeasible')
    assert sum(balances.values()) <= sum(funds.values())
    return {'side': side, 'certificate': certificate, 'root': p,
            'stopped_nodes': trace, **counts}


def checks():
    runs = {str(h): {str(prune): cold_tree(h,prune) for prune in (False,True)} for h in (-1,1)}
    assert all(r['True']['quotes'] < r['False']['quotes'] for r in runs.values())
    diagnostics = []
    for side in (-1,1):
        chart = LayeredMotherChart(((Q(1), Q(side)),), (0,))
        history = []
        for raw in ((-9,9), (9,-9)):
            z, _ = soft_labels(chart,raw)
            history.append((raw,z,tuple(p+w for p,w in zip(raw,z,strict=True))))
        assert certified_price(history,3) is None
        diagnostics.append({'side': side, 'prescribed_anchors': history, 'deferred': True})
    return {'guard': local_checks(), 'actual_cold_trees': runs,
            'two_prescribed_prices_on_real_charts': diagnostics}


if __name__ == '__main__':
    print(json.dumps(checks(),sort_keys=True))
