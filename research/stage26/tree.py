"""Rational certificates for joint failure charging in the seven-slot tree."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import ceil, prod
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage23.packets import ScalarTree
from research.stage24.cold import ExchangeCalibration
from research.stage25.calibration import exact_labels
from research.stage25.charge import FEE, TREES, certify, log_bounds


PARAMS = TREES[7]
FANOUT = 263_001
EXPONENT = Q('29.38')
TAIL = Q(18, 25)
SIGMA = Q('0.00148')


def transfer_parameters():
    boost = PARAMS.boost_root**2
    normalizer = 1+(boost-1)*PARAMS.delta
    density = boost/normalizer
    reserve = PARAMS.decay/(PARAMS.delta*density)
    worst = density**8/PARAMS.decay
    lower = density**7
    depth = density**2/PARAMS.decay
    assert density**2/reserve <= depth
    assert density/(PARAMS.delta*reserve) == depth
    assert max(worst/boost, depth) <= lower < worst
    return boost, normalizer, density, reserve, worst, lower, depth


def certify_tree():
    epsilon, old_sigma, mass, *_ = certify(PARAMS)
    boost, normalizer, density, reserve, worst, lower, depth = transfer_parameters()
    effective = 1/(TAIL/worst+(1-TAIL)/lower)
    idle = PARAMS.c/(1-PARAMS.c)
    active = idle/(1+PARAMS.eta)
    rebates = [idle*floor/(1+idle*floor) for floor in PARAMS.dormant_floors]
    ceiling = reserve*(sum(PARAMS.decay**j*h for j,h in enumerate(rebates[:-1]))
                       + PARAMS.decay**(len(rebates)-1)*rebates[-1]/(1-PARAMS.decay))
    due = epsilon-log_bounds(1-PARAMS.eta)[0]+mass*FEE
    base = (epsilon/2+mass*(log_bounds(1-PARAMS.c)[0]-FEE)
            + PARAMS.decay*ceiling)
    offset = log_bounds(active)[0]+(mass-1)*log_bounds(idle)[0]-ceiling
    assert FANOUT % 2 == 1 and FANOUT < PARAMS.fanout <= PARAMS.boundary_fanout
    assert effective*due < SIGMA*FANOUT < base*FANOUT+offset
    assert SIGMA < old_sigma
    growth = PARAMS.boost_root/normalizer
    assert log_bounds(FANOUT)[1] < EXPONENT*log_bounds(growth)[0]

    # At a terminal child, all parked experts still return at most their input.
    # The full-band change of measure bounds the probability of the high-ratio
    # event, uniformly over both atom sizes and the set of failed pivots.
    ratio = lower/worst
    boosted_mass = PARAMS.delta*density
    moment_two = boosted_mass+(1-boosted_mass)/boost**2
    tail_7, tail_8 = (moment_two**k/ratio**2 for k in (7, 8))
    assert tail_7 < Q('.025477') and tail_8 < Q('.010082')
    high_per_probe = (tail_7*(log_bounds(1+PARAMS.eta)[1]+idle/FANOUT)
                      +(mass-1)*tail_8*idle/FANOUT)
    assert high_per_probe < TAIL*SIGMA
    return {'regular_fanout': FANOUT, 'boundary_fanout': PARAMS.boundary_fanout,
            'ordinary_exponent_strict_upper': str(EXPONENT),
            'required_cash_tail_fraction': str(TAIL),
            'conditional_charge_rate': str(SIGMA),
            'effective_transfer': float(effective), 'depth_transfer': float(depth),
            'terminal_high_ratio_mass': [float(tail_7), float(tail_8)]}


def certify_schedule(seven, four, calibration, expected_queries, time_bound):
    slots = (7, 6, 5, 4)
    rationals = (EXPONENT, *(TREES[k].exponent for k in slots[1:]))
    quotas = (Q(seven), Q(1), Q(1), Q(four))
    allowance = Q('0.00004')
    credit = sum(q/r for q,r in zip(quotas,rationals,strict=True))
    assert credit > 1
    prefix, time, peak = Q(4), Q(89, 4), Q(81, 4)
    blocks = []
    for k,q in zip(slots, quotas, strict=True):
        count = ceil((k+1)*q/allowance)
        blocks.append(count)
        scan = k+5+(k+1)*q/count
        assert k+5 < scan <= k+5+allowance
        prefix += q
        time = max(time, 2+prefix+scan)
        peak = max(peak, scan)
    time = max(time, 2+prefix+Q(calibration))
    assert prefix == Q(expected_queries)
    assert time <= Q(time_bound) and Q('45.9931')-time > 1
    assert peak == Q('20.25')
    return {'blocks': blocks, 'leaf_credit': str(credit), 'quotes_per_epoch': float(prefix),
            'total_time_exponent': float(time), 'worst_quote_exponent': float(peak)}


def slot_weights(parent, order):
    boost, normalizer, *_ = transfer_parameters()
    remainder = PARAMS.delta
    portions = [Q(0)]*len(parent)
    for i in order:
        portions[i] = min(remainder, parent[i])
        remainder -= portions[i]
    assert not remainder
    child = tuple((m+(boost-1)*q)/normalizer for m,q in zip(parent,portions,strict=True))
    pivots = tuple(q/PARAMS.delta for q in portions)
    assert sum(child) == sum(pivots) == 1
    return child, pivots


def dictionary_increments():
    tree = ScalarTree(6)

    def depths():
        return {v: tree.bits-(hi-lo).bit_length()
                for lo,hi in tree.leaves for v in range(lo,hi+1)}

    tree.insert(8)
    before = depths()
    for v in (-7, 0, 2, 9):
        tree.insert(v)
    after = depths()
    return {v: dep-before[v] for v,dep in after.items()}


def audit_depth_transfer():
    """Use actual shared-dictionary depths on small product distributions."""
    odds = ((Q(1, 2), Q(1, 2)), (Q(1, 21), Q(20, 21)),
            (Q(1, 30), Q(3, 10), Q(2, 3)))
    _, _, density, reserve, _, _, depth_factor = transfer_parameters()
    depth = dictionary_increments()
    comparisons = 0
    for parent in odds:
        slots = tuple(range(len(parent)))
        demands = (-3, 4, 9)[:len(parent)]
        for order in (slots, slots[::-1]):
            child,pivots = slot_weights(parent,order)
            active_light = [Q(0), Q(0)]
            active_heavy = [Q(0), Q(0)]
            future = [Q(0), Q(0)]
            for menu in product(slots, repeat=7):
                a = [demands[i] for i in menu]
                # A later block deletes two tail positions. The retained
                # distances use the scalar dictionary independently of the
                # group and of the current threshold assignment.
                a = a[:5]
                joint_parent = prod(parent[i] for i in menu)
                joint_child = prod(child[i] for i in menu)
                differences = sum(depth[l-r] for l,r in combinations(a,2))
                zero_depth = differences+sum(depth[x] for x in a)
                active_light[0] += joint_parent*zero_depth
                active_light[1] += joint_child*zero_depth
                for i,pi in enumerate(pivots):
                    depth_total = differences+sum(depth[x-demands[i]] for x in a)
                    active_heavy[0] += joint_parent*reserve*parent[i]*depth_total
                    active_heavy[1] += joint_child*pi*depth_total
                    future[0] += joint_parent*PARAMS.decay*parent[i]*depth_total
                    future[1] += joint_child*child[i]*depth_total
            assert active_light[1] <= density**2*active_light[0]
            assert active_heavy[1] <= depth_factor*active_heavy[0]
            assert future[1] <= depth_factor*future[0]
            comparisons += 3
    return comparisons


def same_node_interface():
    """Real LP prices and labels, with a synthetic cash tail at the interface."""
    n = 10
    parent = (Q(1,n),)*n
    positive = [[Q(1)]*n]
    negative = [[Q(int(i == j)-int(j == n-1)) for j in range(n)] for i in range(n-1)]
    oracle = ExchangeCalibration(positive,negative,n)
    for i in range(4):
        # Coordinate 0 lies entirely inside the top band at every proposal.
        proposal = (-2-i, -1-i, *(-i,)*(n-2))
        returned = (-3-i,)*n
        table,pivots,*_ = oracle.terminal_chart(returned)
        labels = exact_labels([table[0][:n]], (pivots[0],), oracle.eps)
        assert labels == (1,)*n
        feedback = [label if x == y else (1 if x > y else -1)
                    for x,y,label in zip(returned,proposal,labels,strict=True)]
        assert feedback == [-1]*n
        assert max(1-x for x in returned) > max(1-y for y in proposal)
        child,pivots = slot_weights(parent,tuple(range(n)))
        assert 0 < pivots[1] < pivots[0] < 1
        *_, worst, lower, _ = transfer_parameters()
        # All seven menu positions and the future pivot are coordinate 0.
        # Choosing the test bonus only here saturates the full joint inequality.
        assert child[0]**8/(PARAMS.decay*parent[0]**8) == worst > lower
    return {'successful_calibrations': 4, 'prescribed_failed_edges': 4,
            'synthetic_tail_fraction': 1}


if __name__ == '__main__':
    print(json.dumps({'tree': certify_tree(),
                      'stage25_calibration': certify_schedule('26.95715456', '.75003', '9.25001',
                                                              '33.70718456', '44.95719456'),
                      'stage26_calibration': certify_schedule('26.766105455', '1', '9.00001',
                                                              '33.766105455', '44.766145455'),
                      'depth_transfer_checks': audit_depth_transfer(),
                      'joint_interface_example': same_node_interface()}, indent=2))
