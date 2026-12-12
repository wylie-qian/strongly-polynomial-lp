"""Recompute the Stage 47 ledger, test the new law and replay the actual market."""
from itertools import product
from pathlib import Path
from unittest.mock import patch
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from research.stage43 import check_all as market
from research.stage47 import check as cert, cap
from research.stage47.check import A, L, Q, TAU, TILT, R


def finite_law():
    tree, alpha, gamma, theta = cert.policy()
    d, z = tree.delta, tree.boost_root
    V = z*z/(1+d*(z*z-1))
    p = d*V
    counts, _, _ = cert.activation_counts(6,d,p,alpha,V,theta)
    counts[1] += TILT
    counts[2] -= TILT
    lo, hi, plain_lo, plain_hi, _ = cert.joint_bounds(d,p,counts)
    n = 0
    for x, i, j in product([0,A/10,A/2,A],range(21),range(21)):
        # Direct word probabilities on old failures, old successes, exterior.
        r, s = Q(i,20), Q(j,20)
        y = (1-x)*r+x*s
        if p*y>d:
            continue
        outside = 1-(d-p*y)/(1-p)
        failed = (1-x)*counts[1]-L*x
        excluded = x*(counts[1]+L)
        assert min(failed,excluded)>=0 and failed+excluded==counts[1]
        direct = ((1-r)*failed+(1-s)*excluded)*outside**5
        for k in (0,2,3,4,5,6):
            direct += counts[k]*outside**(6-k)*sum(
                (x*(1-s))**sum(bits)*((1-x)*(1-r))**(k-sum(bits))
                for bits in product((0,1),repeat=k))
        formula = sum(c*(1-y)**k*outside**(6-k) for k,c in enumerate(counts))
        assert direct == formula + L*(r-y)*outside**5
        assert plain_lo <= 1-direct <= plain_hi
        assert lo <= 1-direct*(1-TAU*r) <= hi
        n += 1
    return n


def audit():
    # The two account rules have the same physical interface as Stage 43.
    with patch.multiple(market,ETA=cert.ETA,STAKE=cert.STAKE,TAU=TAU,
                        SHARE=cert.SHARE,policy=cert.policy):
        result = market.audit()
    result['exact_law_cases'] = finite_law()
    t = cert.policy()[0]
    result['cap'] = cap.audit(t.delta,t.boost_root)
    # Remove the phase weights but keep all physical parameters unchanged.
    with patch.object(cert,'RES',(Q(1),)*7):
        try:
            cert.check()
        except AssertionError as exc:
            assert exc.args and isinstance(exc.args[0],dict)
            result['unit_reserve_failures'] = sorted(exc.args[0])
        else:
            raise AssertionError('unit reserves unexpectedly passed')
    return result


if __name__=='__main__':
    rates = cert.check()
    assert rates == json.loads((HERE/'rates.json').read_text(encoding='utf-8'))
    trace = audit()
    assert json.loads(json.dumps(trace)) == json.loads((HERE/'trace.json').read_text(encoding='utf-8'))
    print({m:row['total'] for m,row in rates['general'].items()})
    print('Exact law tests',trace['exact_law_cases'])
    print('Original LP certificates',[row['certificate'] for row in trace['traces']['markets']])
