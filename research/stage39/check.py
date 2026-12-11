"""Stage 39. Deterministic exact certificate. Run with Python 3.11+ and no -O."""
from dataclasses import replace
from fractions import Fraction as Q
from math import floor
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from research.stage27.rates import decimal9
from research.stage28.tree import lower_log as lo, upper_log as hi, dyadic, FEE
from research.stage31.funding import phase_certificate, activation_counts, first_light_loss, binomial
from research.stage32.transfer import phase_parameters
from research.stage35.fanout_tightening import tighten, strict_rate
from research.stage36.rates import schedule

A = Q(65, 1000)  # maximum successful fraction in the joint guarantee
TAU = dyadic('.14', 32)
PLUS = Q('.566983')
R = 37333
ETA = tuple(dyadic(x, 32) for x in '.03970775 .04069314 .03765744 .03676403 .03540222 .0299306'.split())
STAKE = tuple(dyadic(x, 180) for x in
              '1.81911763e-5 2.09121932e-10 8.52812791e-8 8.52759469e-8 8.54494526e-8 8.50106003e-8'.split())


def miss_bounds(d, p, counts, boost=False):
    """Bernstein bounds by multiaffine endpoint expansion on each subinterval.
    Factors are misses inside A_old, outside A_old, and at the optional pivot.
    Each split of seven draws between the two endpoints has weight >= 0.
    """
    assert 0 < d < min(p, 1-p)
    # For each count j, multiply the 7 affine factors in Bernstein form.
    def product_coeff(pairs):
        coeff = [Q(1)]
        for n, (left, right) in enumerate(pairs, 1):
            old = coeff + [Q(0)]
            coeff = [((n-i)*left*old[i]+i*right*old[i-1])/n for i in range(n+1)]
        return coeff

    def bound(tau, x, y):
        inside = (1-x/p, 1-y/p)
        outside = (1-(d-x)/(1-p), 1-(d-y)/(1-p))
        pivot = tuple(1-tau*max(Q(0), (t-A*p)/((1-A)*p)) for t in (x,y))
        by_j = [product_coeff([inside]*j+[outside]*(6-j)+[pivot]) for j in range(7)]
        return [sum(c*row[i] for c,row in zip(counts,by_j)) for i in range(8)]

    grid = [A*p*i/64 for i in range(64)]+[A*p+(d-A*p)*i/64 for i in range(65)]
    if not boost:
        grid = [d*i/32 for i in range(33)]
    else:
        assert A*p < d/2
    best = max(max(bound(TAU if boost else 0,x,y)) for x,y in zip(grid,grid[1:]))
    least = min(min(bound(0,x,y)) for x,y in zip(grid,grid[1:]))
    assert 0 < least <= best < 1
    return 1-best, 1-least


def down(x):
    return decimal9(Q(floor(x*10**9),10**9))


def check(r=R):
    if not __debug__:
        raise RuntimeError('assertions required')
    t, alpha, gamma, theta, _, _ = phase_parameters(6)
    t = replace(t, fanout=r, eta=ETA[-1], active_investment=STAKE[-1])
    assert r >= 3 and r % 2 == 1 and len(ETA)==len(STAKE)==6
    assert all(0 < e < Q(1,8) for e in ETA) and all(0 < c < Q(1,3) for c in STAKE)
    C, v_old, low, high, loss = phase_certificate(t, alpha, gamma, theta)
    d, z, rho = t.delta, t.boost_root, t.decay
    Z = 1+(z*z-1)*d
    V = z*z/Z
    p, v = d*V, v_old/(1-A)
    counts, ind, act = activation_counts(6,d,p,alpha,V,theta)
    assert C==V**7/rho and act==C*d*v*(1-A)
    _, high[0] = miss_bounds(d,p,counts)
    tilted = list(counts)
    tilted[2] -= Q(2,25)
    tilted[1] += Q(2,25)
    assert sum(tilted)==1
    assert all(alpha*y<=x<=act*w for x,y,w in zip(tilted,ind,binomial(6,d)))
    joint, joint_upper = miss_bounds(d,p,tilted,True)
    plain_tilt, _ = miss_bounds(d,p,tilted)
    assert plain_tilt > Q(1,2)
    assert joint > PLUS > low[0]
    _, cond = first_light_loss(6,d,p,Z,V,C*gamma,counts,ind)
    t_loss,t_cond = first_light_loss(6,d,p,Z,V,C*gamma,tilted,ind)
    assert t_loss<=loss[0] and t_cond<=cond
    H = lambda x: 1-(1-d*x)**6
    mid = Q(1,2)
    # Linear minorants on [0,A], [A,1/2], [1/2,1]. Stage31 for noninitial phases.
    at_a = [A*h for h in low]
    at_m = [mid*h for h in low]
    at_a[0] = min(H(A),miss_bounds(d*A,p,tilted)[0])
    at_m[0] = min(H(mid),miss_bounds(d*mid,p,tilted)[0])
    at_a[1] = H(A)-6*d*A*cond
    at_m[1] = min(H(mid)-3*d*cond, (H(mid)-loss[0])/(1-loss[0]))
    assert min(at_m)>0 and min(at_a)>0
    bad = [lo(1-e) for e in ETA]
    gain = [lo(1+e)-b for e,b in zip(ETA,bad)]
    charge = [b+h*g for b,h,g in zip(bad,low,gain)]
    enhanced = bad[0]+PLUS*gain[0]
    assert min(charge)>0 and min(gain)>0 and max(bad)<0
    c = t.investment
    f = t.floor
    base = t.base
    assert 0 < f(1) <= f(2)==f(3)<1 and c(3)==c(4)
    for j in (1,2,3):
        assert 0<c(j)<1 and base(j)==1-c(j)*(1-f(j-1))
        assert r*lo(base(j)) > hi(f(j))
    tail = v*(lo(c(2)*f(1)/base(2))+rho/(1-rho)*lo(c(3)*f(2)/base(3)))
    entry = lo(c(1)/base(1))
    local = [e/2+lo(1-x)-FEE for e,x in zip(charge,STAKE)]
    B = [r*x+tail for x in local]
    flat = B[0]+entry
    strong = flat+r*(enhanced-charge[0])/2
    slope = local[-1]+v*(lo(base(1))+rho*lo(base(2))+rho**2/(1-rho)*lo(base(3)))
    assert min(*local,slope,flat,strong)>0
    # At age zero a fraction TAU of the wager uses the pivot as seventh option.
    light = high.copy()
    light[0] += TAU*(1-high[0])
    light_joint = joint_upper+TAU*(1-joint_upper)*d/((1-A)*p)
    margins = {}
    for s in range(6):
        target = enhanced if s==0 else charge[s]
        K = STAKE[s]/((1-STAKE[s])*(1+ETA[s]))
        available = B[min(s+1,5)]+lo(K)
        margins[f'light{s}'] = available-C*(charge[s]-light[s]*bad[s])
        if s==0:
            # Non-common probes for tilted law only need a nonnegative charge.
            margins['partial_light'] = available+C*(joint_upper+TAU*(1-joint_upper))*bad[0]
            assert bad[0]+plain_tilt*gain[0]>0
            margins['joint_light'] = available-C*(enhanced-light_joint*bad[0])
        for name,hit,bonus in [('zero',0,strong),('cut',at_a[s],flat),
                               ('half',at_m[s],flat*mid/(1-A))]:
            margins[f'{name}{s}'] = bonus-C*(target-bad[s]-hit*gain[s])
    assert min(margins.values())>0, {k:float(x) for k,x in margins.items() if x<=0}
    rate, log_cert = strict_rate(t,r)
    rate5, *_ = tighten(5)
    # The next block restarts with independent menus. Reserve size changes.
    t5,a5,g5,w5,*_ = phase_parameters(5)
    _, v5,*_ = phase_certificate(t5,a5,g5,w5)
    assert t5.decay<=rho
    cross = {}
    for k,vk in [(6,v),(5,v5)]:
        cross[f'6->{k}'] = 1+floor(max(V**k/alpha,V**k/(d*v),V**(k+1)*vk/(rho*v)))
    cross['5->5'] = 1+floor(max((t5.boost_root**2/(1+(t5.boost_root**2-1)*t5.delta))**j/x
                                 for j,x in [(5,a5),(5,t5.delta*v5),(6,t5.decay)]))
    ledgers = {}
    for model in ('mixed','market_bits'):
        ledger = schedule(model,{6:rate,5:rate5})
        first = ledger['segments'][0]
        # Seven-option merge/reduce and six-dimensional history. Include replay slack.
        ell = Q(first['exponent_per_block'])
        costs = first['ordinary_quote_components']
        # Pivot comparisons introduce arbitrary pair-dependent endpoint keys.
        # Use 5 identifiers on a half path and pay Qh and LQD in full.
        costs.update(selection='7', cash_and_history=str(7+8*ell),
                     rank_batch=str((6+4*ell) if model=='mixed' else (8+6*ell)))
        if model=='market_bits':
            D, omega = 2+2*ell, Q(12,5)
            assert max(D+4,5+4*ell+3,1+5+4*ell+D,1+omega*D,4+(omega-1)*D)<=8+6*ell
        assert max(map(Q,costs.values()))<=Q(first['ordinary_quote_ceiling'])
        ledger['prior_total'] = schedule(model,{6:Q('29.172717906'),5:rate5})['total']
        ledger['saving'] = decimal9(Q(ledger['prior_total'])-Q(ledger['total']))
        assert Q(ledger['saving'])>0
        ledgers[model]=ledger
    return dict(baseline='f85bc06aaf9a673c12a0887a11bcbf59ee9f07b3', fanout=r,
                rates=list(map(str,ETA)),stakes=list(map(str,STAKE)),pivot_share=str(TAU),
                cut=str(A),enhanced_target=str(PLUS),tree=log_cert,tail_rate=decimal9(rate5),
                tilt="2/25",tilted_no_pivot_lower=down(plain_tilt),joint_hit_lower=down(joint),plain_hit_upper=decimal9(1-Q(floor((1-high[0])*10**9),10**9)),
                min_cash_margin=down(min(margins.values())),root_slope=down(slope),
                cash_margins={k:down(x) for k,x in margins.items()},cross=cross,
                peak='20.25',rebuilds='22.25',general=ledgers,
                scope='Exact numeric certificate. See README for the induction and inherited costs.')


if __name__=='__main__':
    result = check()
    encoded = json.dumps(result,indent=2,sort_keys=True)+'\n'
    Path(__file__).with_name('rates.json').write_bytes(encoded.encode())
    print(encoded)
