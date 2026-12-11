"""End-to-end exact checks. Run from the repository root, Python 3.11+."""
from collections import Counter
from driver import solve_pencil, detect
from pathlib import Path
from random import Random
import json
from pencil import F, Golden, pencil, search, det, update
from research.stage15.check_certificates import choose_on_short
from research.stage38.cycle_compression import apex_vertices


def run():
    if not __debug__:
        raise RuntimeError("assertions required")
    rng = Random(40127)
    counts,events = Counter(),Counter()
    fixtures = []
    worst = 0

    def case(S,T,t,w,s,name=None,expected=None,bits=48,budget=130):
        nonlocal worst
        A,P = pencil(S,T,t),pencil(S,T,s)
        result,trace = search(A,w,P,bits,budget,True)
        assert result, (name,S,T,t,w,trace)
        status,cert = result
        if not isinstance(t,Golden):
            m = len(A)
            H = [list(row)+[b] for row,b in zip(A,w[:m])] + [list(w[m:])+[0]]
            assert choose_on_short(H).status == status
        if expected:
            assert expected==status
        counts[status]+=1
        events.update(trace)
        worst = max(worst,len(trace))
        if name:
            fixtures.append(dict(name=name,S=S,T=T,t=t,proxy=s,w=w,status=status,
                                 original_certificate=cert,trace=trace))
        return trace

    S = ((0,1),(1,-1))
    T = ((1,0),(0,1))
    phi = Golden(F(0),F(1))
    A = pencil(S,T,phi)
    w = (phi,1,1,phi)
    rejected = []
    for s in (F(3,2), F(5,3)):
        res,tr = search(A,w,pencil(S,T,s),48,130,True)
        assert res is None and tr[-1]=='reject'
        rejected.append(tr)
    assert 'zero' in case(S,T,phi,w,phi,'rank drop at phi','optimal')
    case(S,T,phi,(1,0,1,0),phi,'inconsistent at phi','infeasible')
    case(((0,0),),((1,-1),),phi,(phi,-1,0),phi,'ray at phi','unbounded')
    # A replacement far from the original, including unbounded input heights.
    huge = F(2**1400+1,3)
    tiny = F(1,2**1800)
    S = ((1,1,2),(2,1,1))
    T = ((1,2,4),(3,5,2))
    assert not apex_vertices(pencil(S,T,huge)+((1,2,3),))
    found = detect(pencil(S,T,huge))
    assert found
    assert solve_pencil(*found,(1+huge,2+3*huge),(1,2,4+tiny))[0]=='optimal'
    assert not detect(((huge,tiny),))
    case(S,T,huge,(1+huge,2+3*huge,1,2,4+tiny),F(11),'dense affine pencil','optimal')
    case(((0,1),),((1,0),),huge,(tiny,1,huge),F(7),'arbitrary RHS and costs','optimal')
    case(((0,),),((1,),),tiny,(-huge,tiny),F(1,8),'different scales','infeasible')
    case(((0,0),),((1,-1),),huge,(1,-tiny,0),F(5),'long improving ray','unbounded')
    # Using w unchanged need not transfer even feasibility.
    A0 = pencil(((0,),(1,)),((1,),(0,)),huge)
    P0 = pencil(((0,),(1,)),((1,),(0,)),F(5))
    assert det([(*r,b) for r,b in zip(A0,(huge,1))]) == 0
    assert det([(*r,b) for r,b in zip(P0,(huge,1))]) != 0
    assert 'zero' in case(((0,),(1,)),((1,),(0,)),huge,(huge,1,1),F(5),
                          'same RHS would lose feasibility','optimal')
    for _ in range(48):
        m,n = rng.randrange(1,3),rng.randrange(1,4)
        def matrix():
            return tuple(tuple(rng.randrange(-2,3) for j in range(n)) for i in range(m))
        S,T = matrix(),matrix()
        w = tuple(F(rng.randrange(-3,4),rng.randrange(1,5)) for _ in range(m+n))
        # t and s beyond the Cauchy bound for every small test in this fixture.
        case(S,T,huge,w,F(2**24),bits=120,budget=450)

    # Recheck the conditioning proof of the ellipsoid update on rational points.
    boundary = 0
    for k in range(2,9):
        c,Q = update((F(0),)*k,tuple(tuple(F(i==j) for i in range(k)) for j in range(k)),
                     (F(1),)+(F(0),)*(k-1),10*(k+2))
        assert 0<det(Q)<1
        for j in range(201):
            u = F(j,200)
            assert (u-c[0])**2/Q[0][0]+(1-u*u)/Q[1][1] <= 1
            boundary += 1
    # All entries denote powers of N up to polylog factors.
    costs = {}
    for label,B,L in [('rational',6,6),('root',4,7)]:
        trials = B+3
        short = 3+2*L
        total = trials+2+short
        assert total==26
        costs[label]=dict(compound_bits=B,trials=trials,LP_precision=L,
                          one_short_LP=short,full=total)
    return dict(scope="Exact fixtures use reduced precision budgets and Bland Phase I. "
                "The asymptotic bound uses the paper's budgets and Vaidya backend.",
                statuses=dict(counts),events=dict(events),worst_trace_length=worst,
                root_endpoint_rejections=rejected,unit_ball_tests=boundary,
                ledger=costs,fixtures=fixtures)


if __name__=='__main__':
    report=run()
    Path(__file__).with_name('checks.json').write_bytes((json.dumps(
        report,indent=2,ensure_ascii=False,default=str)+'\n').encode())
    print(json.dumps({k:v for k,v in report.items() if k!='fixtures'}))
