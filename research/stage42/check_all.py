"""Reproduce exact original LP checks, truncation comparison and local obstruction."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from random import Random
import json

from peel import two_rays, solve, kernel, fixed_update, dot, kernel_support
from research.stage15.check_certificates import choose_on_short
from research.stage41.solver import verify


def alternating(steps=120,tail=False):
    """Adversarial admissible pairs, not necessarily chosen by the two box LPs."""
    k = 2**12
    eps = F(1,4*k)
    R = ((1,-eps,eps,0),(-eps,1,0,eps))
    if tail:
        R = tuple((*v,-eps**2) for v in R)
        assert two_rays(*R) is None
    else:
        assert min(two_rays(*R))>=0 and max(two_rays(*R))>0
    m = len(R[0])
    zero = (0,)*m
    M = tuple(r+zero for r in kernel(R,m))+tuple(zero+r for r in R)
    d = (F(1),)*(2*m)
    for t in range(steps):
        u,v = R[t%2]+zero,zero+R[t%2]
        assert all(dot(row,u)==0 for row in M) and all(dot(row,v)==0 for row in kernel(M,2*m))
        for row,E in [(u,M),(v,kernel(M,2*m))]:
            S = tuple(i for i,x in enumerate(row) if x)
            assert len(kernel_support(E,S))==1
        def norm(y):
            a = sum(x for x in y if x>0)
            b = -sum(x for x in y if x<0)
            assert 0<k*b<a
            return tuple(x/a for x in y)
        g = norm(tuple(x*s for x,s in zip(u,d)))
        h = norm(tuple(x/s for x,s in zip(v,d)))
        d = fixed_update(M,d,g,h)
        assert d[1-t%2]==((2*m)/eps)**(t+1) and d[m+1-t%2]==(eps/(2*m))**(t+1)
    return dict(steps=steps,width=2*m,epsilon=str(eps),peak_bits=max(d).numerator.bit_length())


def run():
    if not __debug__:
        raise RuntimeError("assertions required")
    states,counts = Counter(),Counter()
    peak = 0
    def case(A,b,c,bits=8,retries=None):
        nonlocal peak
        st,cert,log = solve(A,b,c,bits,True,retries)
        verify(A,b,c,st,cert)
        ref = choose_on_short([list(row)+[v] for row,v in zip(A,b)]+[list(c)+[0]])
        assert ref.status==st
        states[st]+=1
        for key in ['boxes','strict_dual','atom','combined']:
            counts[key]+=log[key]
        counts['pairs']+=len(log['pairs'])
        counts['retired']+=sum(z for _,_,z in log['peels'])
        counts['residual_calls']+=len(log['residuals'])
        peak=max(peak,len(log['pairs']))
        return dict(status=st,cert=cert,log=log)

    t=F(2)
    A=((2*t**-180,-2*t**180,-2*t**-80),(2*t**-80,2*t**180,-t**80))
    b=(2*t**-80,1)
    c=(1,-2*t**-180,t**-80)
    short = case(A,b,c,12,1)
    full = case(A,b,c,12)
    assert short['log']['residuals']==[12] and not full['log']['residuals']
    assert solve(A,b,c,12,False,1)[0]=='unresolved'
    assert short['status']==full['status']=='optimal'
    case(((0,0),),(0,),(0,0))
    case(((1,1),(1,1)),(1,2),(1,1))
    case(((1,0),),(1,),(1,-1))
    h=F(2**310+1)
    miss=((1,0,1,1,1),(0,1,1,h,h*h))
    old = case(miss,(1,1),(1,1,1,1,1))
    assert not old['log']['residuals']
    rng=Random(742)
    for _ in range(72):
        def entry():
            return F(rng.choice([-2,-1,1,2]))*F(2)**rng.choice([-320,-180,-80,0,80,180,320])
        M=tuple(tuple(entry() for j in range(3)) for a in range(2))
        case(M,tuple(entry() for _ in M),tuple(entry() for _ in M[0]))
    for _ in range(40):
        m,n = rng.randrange(1,4),rng.randrange(1,5)
        def vec(k):
            return tuple(F(rng.randrange(-2,3),rng.randrange(1,5)) for i in range(k))
        case(tuple(vec(n) for i in range(m)),vec(m),vec(n))
    gamma = (F('41.083238796'),F('42.083238796'))
    ledger = {}
    for g in gamma:
        e = max(F(29),g*F(7,10))
        assert e < 30
        ledger[str(g)] = dict(exact=str(e), display=f'{float(e):.10f}')
    return dict(statuses=dict(states),counts=dict(counts),peak_pairs=peak,
                cost_if_residual_at_most_N_pow_point7=ledger,
                adversarial_pair_test=alternating(),permanent_tail_test=alternating(tail=True),one_retry=short,dimension_retries=full,
                previous_guard_miss=old,
                scope="Reduced test precision, exact rational Bland verification. "
                "The alternating sequence tests only the local pair rule.")


if __name__=='__main__':
    data=run()
    Path(__file__).with_name('checks.json').write_bytes(
        (json.dumps(data,default=str,indent=2)+'\n').encode())
    print({k:v for k,v in data.items() if k not in ('one_retry','dimension_retries','previous_guard_miss')})
