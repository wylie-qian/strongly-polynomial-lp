"""Stage 47. Deterministic exact certificate. Run with Python 3.11+ and no -O."""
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

from research.stage43.check import miss_bounds, down


from research.stage28.clip import envelope_probabilities, vanished_mass

A = Q('.220798821743')
TAU = dyadic('.427588544072', 32)
SHARE = dyadic('.506827345578', 32)
TILT = Q('.244224132735')
L = Q('.396931988759')
R = 40835
RES = tuple(map(Q, '1.00003 1.159025596 1.283788915 1.412428755 1.581660708 1.833116079 .878167759'.split()))
LIGHT = Q('1.15899')
ETA = tuple(dyadic(x, 32) for x in
            '.03862357591 .04508044734 .04969544272 .05455514524 .06082183628 .07072680721 .0301416563'.split())
STAKE = tuple(dyadic(x, 180) for x in
              '2.05630398e-5 2.488703e-7 1.025114e-7 9.96551e-8 9.5157e-8 1.012727e-7 3.02568142e-5'.split())


def policy(r=R):
    t = phase_parameters(6)[0]
    return (replace(t, fanout=r, eta=ETA[5], active_investment=STAKE[5],
                    delta=Q('.128554951845'), boost_root=Q('2.03249923873'), decay=Q('.906907050491'),
                    initial_investment=dyadic('.0002287372304',180),
                    second_investment=dyadic('.0000051337534',48),
                    tail_investment=dyadic('.00002714437',48),
                    first_floor=dyadic('.00008769',180), tail_floor=dyadic('.810892',40)),
            Q('.0159172688297'), Q('.978'), Q('.051263862'))


def times(poly, line):
    """Bernstein product with an affine factor given by its endpoints."""
    n = len(poly)
    old = poly + [Q(0)]
    return [((n-i)*line[0]*old[i]+i*line[1]*old[i-1])/n for i in range(n+1)]


def quadratic_max(a,b,c):
    """Maximum on [0,1] in degree-two Bernstein coordinates."""
    if b > max(a,c):
        w = (b-a)/(2*b-a-c)
        assert 0 < w < 1
        return a+(b-a)*w
    return max(a,c)


def joint_bounds(d,p,law):
    # t = total overlap with the old boosted band. r = conditional hit on
    # its failed subset. Work on the larger triangle 0 <= r <= t/(p*(1-A))
    # for lower hits so that radial extension from u<1 remains valid.
    assert 0 < d < min((1-A)*p,1-p) and A*p < d
    assert law[1]+L-L/(1-A)>0 and (law[1]+L)*d/p < law[1]
    N = 128
    grid = [A*p*i/N for i in range(N)]+[A*p+(d-A*p)*i/N for i in range(N+1)]
    hi_full = hi_plain = Q(0)
    lo_full = lo_plain = Q(1)
    vertices = 0
    for x,y in zip(grid,grid[1:]):
        inside = (1-x/p,1-y/p)
        outside = (1-(d-x)/(1-p),1-(d-y)/(1-p))
        base = [Q(0)]*7
        for j,c in enumerate(law):
            row = [c]
            for line in [inside]*j+[outside]*(6-j):
                row = times(row,line)
            base = [u+v for u,v in zip(base,row)]
        def at(r):
            # Exact degree-six coefficients of the no-pivot miss,
            # and degree-one coefficients of the pivot miss.
            correction = [L]
            for line in [(r[0]-x/p,r[1]-y/p)]+[outside]*5:
                correction = times(correction,line)
            return [u+v for u,v in zip(base,correction)], tuple(1-TAU*v for v in r)
        left,zero = at((0,0))
        right,far = at(tuple(t/((1-A)*p) for t in (x,y)))
        # Physical lower endpoint. Grid cuts at A*p.
        near,edge = at(tuple(max(Q(0),(t/p-A)/(1-A)) for t in (x,y)))
        assert min(left)>0 and min(near)>0 and min(far)>0
        hi_plain = max(hi_plain,*right)
        lo_plain = min(lo_plain,*near)
        # Concavity in r for minima. For maxima optimize in the radial
        # parameter r / (t/(p*(1-A))) for every t-Bernstein coefficient.
        rr = times(right,far)
        lo_full = min(lo_full,*times(near,edge),*rr)
        for a,b,c,e in zip(times(left,zero),times(left,far),times(right,zero),rr,strict=True):
            mid = (b+c)/2
            vertices += int(mid>max(a,e))
            hi_full = max(hi_full,quadratic_max(a,mid,e))
    assert vertices>0 and 0 < lo_full <= hi_full < 1 and 0 < lo_plain <= hi_plain < 1
    return 1-hi_full, 1-lo_full, 1-hi_plain, 1-lo_plain, vertices


def check(r=R):
    if not __debug__:
        raise RuntimeError('run without -O')
    t, alpha, gamma, theta = policy(r)
    assert r >= 3 and r % 2 == 1 and len(ETA)==len(STAKE)==7
    assert 0 < SHARE < 1 and 0 < TAU < 1
    assert 0 < A < Q(1,2) and L > 0
    assert all(0 < e < Q(1,8) for e in ETA) and all(0 < c < Q(1,3) for c in STAKE)

    d,z,rho = t.delta,t.boost_root,t.decay
    Z = 1+d*(z*z-1)
    V = z*z/Z
    p,C = d*V,V**7/rho
    assert 0<d<p<1-d and 0<rho<1 and LIGHT>1
    assert min(RES)>0 and RES[0]>=1 and RES[6]>=1-A
    counts,ind,act = activation_counts(6,d,p,alpha,V,theta)
    v = act/(C*d*(1-A))
    tilted = list(counts)
    tilted[2] -= TILT
    tilted[1] += TILT
    assert sum(tilted)==1
    # Pointwise count envelopes. Only bin 1 depends on the location.
    floor_law, ceil_law = tilted.copy(), tilted.copy()
    floor_law[1] -= L*A/(1-A)
    ceil_law[1] += L
    assert all(alpha*y<=x<=xx<=act*w for x,xx,y,w in
               zip(floor_law,ceil_law,ind,binomial(6,d),strict=True))
    joint, joint_upper, plain_tilt, upper, vertices = joint_bounds(d,p,tilted)
    assert Q(1,2)<plain_tilt<=joint and upper<=joint_upper

    # Clip only the current class at the light cap. Later classes have
    # their own density bound given by the ratio of reserve coefficients.
    cap = C*LIGHT*gamma
    first = [first_light_loss(6,d,p,Z,V,cap,law,ind) for law in [counts, floor_law]]
    loss = [Q(0), max(z[0] for z in first)]
    cond = [Q(0), max(z[1] for z in first)]
    assert 0<alpha<1 and V**6 < cap
    for j in range(2,6):
        prob = envelope_probabilities(d,Z,V,j)
        beta = alpha*(cap/V**6)**j
        loss.append(vanished_mass(prob,6,beta,z*z))
        cond.append(vanished_mass(prob,5,beta,z*z))
    assert beta>=1 and max(loss)<=1-gamma and loss[-1]==0
    H = lambda u: 1-(1-d*u)**6
    low = [(H(1)-x)/(1-x) for x in loss]
    high = [H(1)/(1-x) for x in loss]
    _,high[0] = miss_bounds(d,p,counts)
    mid = Q(1,2)
    xs = (Q(0),A,mid)
    hits = [[Q(0)]*7]
    for u in (A,mid):
        row = [H(u)-6*d*u*x for x in cond]
        if u == mid:
            row = [min(y,(H(u)-x)/(1-x)) for y,x in zip(row,loss)]
        hits.append(row+[u*joint])
    assert min(low)>Q(1,2) and max(high)<1 and min(hits[1])>0
    bad = [lo(1-e) for e in ETA]
    gain = [lo(1+e)-b for e,b in zip(ETA,bad)]
    charge = [b+h*g for b,h,g in zip(bad,low+[joint],gain,strict=True)]
    assert min(charge)>0 and min(gain)>0 and max(bad)<0
    c = t.investment
    f = t.floor
    base = t.base
    assert 0 < f(1) <= f(2)==f(3)<1 and c(3)==c(4)
    for j in (1,2,3):
        assert 0<c(j)<1 and base(j)==1-c(j)*(1-f(j-1))
        assert r*lo(base(j)) > hi(f(j))
    tail = v*(lo(c(2)*f(1)/base(2))+rho/(1-rho)*lo(c(3)*f(2)/base(3)))
    local = [e/2+lo(1-x)-FEE for e,x in zip(charge,STAKE)]

    B = [r*x+a*tail for x,a in zip(local,RES)]
    flat = B[0]+lo((1-SHARE)*c(1)/base(1))
    strong = B[6]+lo(SHARE*c(1)/base(1))
    slope = local[5]+RES[5]*v*(lo(base(1))+rho*lo(base(2))+rho**2/(1-rho)*lo(base(3)))
    # Normalize the promised amounts by the child's own reserve.
    refunds = [strong/RES[6], flat/RES[0], flat*mid/(1-A)]
    assert min(*local,slope,flat)>0 and refunds[0]>=refunds[1]>=refunds[2]
    assert RES[0] <= 2*(1-A) and min(1,1/RES[6])*strong >= refunds[1]
    margins, light_factors = {}, []
    for s in range(7):
        j = 1 if s==6 else min(s+1,5)
        D = C*max(LIGHT if s!=5 else 1/V,RES[j]/RES[s])
        assert D >= V**6 and D*RES[s]>=C*RES[j]
        light_factors.append(str(D/C))
        K = STAKE[s]/((1-STAKE[s])*(1+ETA[s]))
        available = B[j]+lo(K)
        if s<6:
            margins[f'light{s}'] = available-D*(charge[s]-high[s]*bad[s])
        else:
            margins['partial_light'] = available+D*(upper+TAU*(1-upper))*bad[s]
            assert bad[s]+plain_tilt*gain[s]>0
            margins['joint_light'] = available-D*(charge[s]-joint_upper*bad[s])
            for u,bonus in zip(xs,refunds,strict=True):
                margins[f'partial_heavy@{u}'] = RES[s]*bonus+C*(bad[s]+u*plain_tilt*gain[s])
        for u,hit,bonus in zip(xs,hits,refunds,strict=True):
            margins[f'heavy{s}@{u}'] = RES[s]*bonus-C*(charge[s]-bad[s]-hit[s]*gain[s])
    assert min(margins.values())>0, {k:float(x) for k,x in margins.items() if x<=0}
    rate, log_cert = strict_rate(t,r)
    rate5, *_ = tighten(5)
    # The next block restarts with independent menus. Reserve size changes.
    t5,a5,g5,w5,*_ = phase_parameters(5)
    _, v5,*_ = phase_certificate(t5,a5,g5,w5)
    assert t5.decay<=rho
    cross = {}
    for k,vk in [(6,v*RES[5]),(5,v5)]:
        cross[f'6->{k}'] = 1+floor(max(V**k/alpha,V**k/(d*v*min(RES)),V**(k+1)*vk/(rho*v*min(RES))))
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
        ledger['prior_total'] = schedule(model,{6:Q('28.720096607'),5:rate5})['total']
        ledger['saving'] = decimal9(Q(ledger['prior_total'])-Q(ledger['total']))
        assert Q(ledger['saving'])>0
        ledgers[model]=ledger
    return dict(baseline='a3c3bfba6f2c8701628ec347a102b1dc55527145', fanout=r,
                rates=list(map(str,ETA)),stakes=list(map(str,STAKE)),pivot_share=str(TAU),
                reserve_cut=str(A),joint_share=str(SHARE),tree=log_cert,tail_rate=decimal9(rate5),
                tilt=str(TILT),tilted_no_pivot_lower=down(plain_tilt),
                joint_hit_lower=down(joint),joint_hit_upper=decimal9(1-Q(floor((1-joint_upper)*10**9),10**9)),
                bias=str(L),interior_quadratic_vertices=vertices,
                no_pivot_upper=decimal9(1-Q(floor((1-upper)*10**9),10**9)),
                reserve_ratios=list(map(str,RES)),light_factors=light_factors,
                loss_upper=[decimal9(1-Q(floor((1-x)*10**9),10**9)) for x in loss],
                conditional_upper=[decimal9(1-Q(floor((1-x)*10**9),10**9)) for x in cond],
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
