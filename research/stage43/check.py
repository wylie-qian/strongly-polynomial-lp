"""Stage 43. Deterministic exact certificate. Run with Python 3.11+ and no -O."""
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

# A finances the reserve. CUTS are ceilings on the fraction of successful pivots.
A = Q('.15407')
CUTS = tuple(Q(x, 1000) for x in
             (4,10,18,28,41,55,70,85,98,108,117,125,132,140,150,160,170))
TAU = dyadic('.15343037', 32)
SHARE = dyadic('.99', 32)
TILT = Q('.08894753')
R = 35605
# Entry 6 is a separate account during the activation phase only.
ETA = tuple(dyadic(x, 32) for x in
            '.04174241 .04230991 .03961479 .0367 .0347232 .0310847 .04092488'.split())
STAKE = tuple(dyadic(x, 180) for x in
              '2.02721842e-5 3.46506817e-9 8.42890451e-8 8.53e-8 8.55217077e-8 8.49999386e-8 2.3065e-5'.split())


def policy(r=R):
    t, alpha, gamma, theta, _, _ = phase_parameters(6)
    return replace(t, fanout=r, eta=ETA[5], active_investment=STAKE[5],
                   initial_investment=dyadic('.000468112035',180),
                   second_investment=dyadic('.00000415752',48),
                   tail_investment=dyadic('.00003020',48),
                   first_floor=dyadic('5.74e-8',180), tail_floor=dyadic('.86239',40)), alpha, gamma, theta


def miss_bounds(d, p, counts, cut=None):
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
        pivot = tuple(1-tau*max(Q(0), (t-a*p)/((1-a)*p)) for t in (x,y))
        by_j = [product_coeff([inside]*j+[outside]*(6-j)+[pivot]) for j in range(7)]
        return [sum(c*row[i] for c,row in zip(counts,by_j)) for i in range(8)]

    a = cut or Q(0)
    grid = [a*p*i/64 for i in range(64)]+[a*p+(d-a*p)*i/64 for i in range(65)]
    if cut is None:
        grid = [d*i/32 for i in range(33)]
    else:
        assert a*p < d/2
    best = max(max(bound(TAU if cut is not None else 0,x,y)) for x,y in zip(grid,grid[1:]))
    if cut is not None:
        assert 0 < best < 1
        return 1-best
    least = min(min(bound(0,x,y)) for x,y in zip(grid,grid[1:]))
    assert 0 < least <= best < 1
    return 1-best, 1-least


def down(x):
    return decimal9(Q(floor(x*10**9),10**9))


def check(r=R):
    if not __debug__:
        raise RuntimeError('run without -O')
    t, alpha, gamma, theta = policy(r)
    assert r >= 3 and r % 2 == 1 and len(ETA)==len(STAKE)==7
    assert 0 < SHARE < 1 and 0 < TAU < 1
    assert 0 < A < CUTS[-1] < Q(1,2) and all(i<j for i,j in zip((0,)+CUTS,CUTS))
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
    tilted[2] -= TILT
    tilted[1] += TILT
    assert sum(tilted)==1
    assert all(alpha*y<=x<=act*w for x,y,w in zip(tilted,ind,binomial(6,d)))
    joint = [miss_bounds(d,p,tilted,x) for x in CUTS]
    plain_tilt, upper = miss_bounds(d,p,tilted)
    assert plain_tilt > Q(1,2) and min(joint)>=plain_tilt
    assert all(a>=b for a,b in zip(joint,joint[1:]))
    _, cond = first_light_loss(6,d,p,Z,V,C*gamma,counts,ind)
    t_loss,t_cond = first_light_loss(6,d,p,Z,V,C*gamma,tilted,ind)
    assert t_loss<=loss[0] and t_cond<=cond
    H = lambda x: 1-(1-d*x)**6
    mid = Q(1,2)
    # Hit lower bounds at left endpoints. The last interval ends at 1.
    xs = (Q(0),)+CUTS+(mid,)
    hits = [[u*h for h in low]+[Q(0)] for u in xs]
    for u,row in zip(xs[1:],hits[1:]):
        row[0] = H(u)
        row[1] = H(u)-6*d*u*cond
        if u==mid:
            row[1] = min(row[1],(H(u)-loss[0])/(1-loss[0]))
        row[6] = miss_bounds(d*u,p,tilted)[0]
        assert min(row)>0
    bad = [lo(1-e) for e in ETA]
    gain = [lo(1+e)-b for e,b in zip(ETA,bad)]
    charge = [b+h*g for b,h,g in zip(bad,low+[joint[0]],gain,strict=True)]
    enhanced = [bad[6]+h*gain[6] for h in joint]
    assert min(*charge,*enhanced)>0 and min(gain)>0 and max(bad)<0
    c = t.investment
    f = t.floor
    base = t.base
    assert 0 < f(1) <= f(2)==f(3)<1 and c(3)==c(4)
    for j in (1,2,3):
        assert 0<c(j)<1 and base(j)==1-c(j)*(1-f(j-1))
        assert r*lo(base(j)) > hi(f(j))
    tail = v*(lo(c(2)*f(1)/base(2))+rho/(1-rho)*lo(c(3)*f(2)/base(3)))
    local = [e/2+lo(1-x)-FEE for e,x in zip(charge,STAKE)]
    B = [r*x+tail for x in local]
    flat = B[0]+lo((1-SHARE)*c(1)/base(1))
    strong = [B[6]+r*(e-charge[6])/2+lo(SHARE*c(1)/base(1)) for e in enhanced]
    slope = local[5]+v*(lo(base(1))+rho*lo(base(2))+rho**2/(1-rho)*lo(base(3)))
    assert min(*local,slope,flat,*strong)>0
    # Piecewise constant on joint bins, then a straight line through (1,0).
    refunds = [min(Q(1),(1-x)/(1-A))*y for x,y in zip(CUTS,strong)]
    refunds.extend(flat*(1-u)/(1-A) for u in (CUTS[-1],mid))
    assert len(refunds)==len(xs)
    assert all(a>=b for a,b in zip(refunds,refunds[1:]))
    margins = {}
    for s in range(7):
        K = STAKE[s]/((1-STAKE[s])*(1+ETA[s]))
        available = B[1 if s==6 else min(s+1,5)]+lo(K)
        if s<6:
            margins[f'light{s}'] = available-C*(charge[s]-high[s]*bad[s])
        else:
            margins['partial_light'] = available+C*(upper+TAU*(1-upper))*bad[s]
            assert bad[s]+plain_tilt*gain[s]>0
            for x,e in zip(CUTS,enhanced):
                light = upper+TAU*(1-upper)*d/((1-x)*p)
                margins[f'joint_light@{x}'] = available-C*(e-light*bad[s])
        for u,hit,bonus in zip(xs,hits,refunds,strict=True):
            margins[f'heavy{s}@{u}'] = bonus-C*(charge[s]-bad[s]-hit[s]*gain[s])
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
        ledger['prior_total'] = schedule(model,{6:Q('29.027285864'),5:rate5})['total']
        ledger['saving'] = decimal9(Q(ledger['prior_total'])-Q(ledger['total']))
        assert Q(ledger['saving'])>0
        ledgers[model]=ledger
    return dict(baseline='9b2d7d2d09106b5927a5c17c57631449d9fa01b7', fanout=r,
                rates=list(map(str,ETA)),stakes=list(map(str,STAKE)),pivot_share=str(TAU),
                reserve_cut=str(A),joint_share=str(SHARE),tree=log_cert,tail_rate=decimal9(rate5),
                tilt=str(TILT),tilted_no_pivot_lower=down(plain_tilt),
                joint_hit_lower={str(x):down(h) for x,h in zip(CUTS,joint)},
                refund_lower_at_left={str(x):down(b) for x,b in zip(xs,refunds)},
                flat_promise=down(flat),min_cash_margin=down(min(margins.values())),root_slope=down(slope),
                cash_margins={k:down(x) for k,x in margins.items()},cross=cross,
                peak='20.25',rebuilds='22.25',general=ledgers,
                scope='Exact numeric certificate. See README for the induction and inherited costs.')


if __name__=='__main__':
    result = check()
    encoded = json.dumps(result,indent=2,sort_keys=True)+'\n'
    Path(__file__).with_name('rates.json').write_bytes(encoded.encode())
    print(encoded)
