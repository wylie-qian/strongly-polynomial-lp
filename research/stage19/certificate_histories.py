"""Original-minor certificate exits and a genuinely mixed-sign cold LP family.

Only original signed cofactor rows are used as row certificates. A rounded
nonnegative short row is never accepted without transfer to the original
space. All numerical checks are rational; no floating LP solver is used.
"""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import argparse
import json
import sys

ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'research/stage18'),str(ROOT/'research/stage17'),
              str(ROOT/'research/stage16'),str(ROOT/'research/stage15')]
from real_trace import (ColdCalibration, Restart, cofactors, dyadic_log, pow2,
                        signed, exact_diagonal_chart, chart_signs)
from check_compress import ShortAnswers
from check_basis import precision, box_maxima
from check_frontier import graph_support, complementary_signs
from rank_one_chart import rank_one_factors
from check_cactus import independent_rows
from block_intervals import dot
from long_history import ray_instance


class CachedCalibration(ColdCalibration):
    """Retain original cofactor numerators already computed by calibration."""
    def __init__(self,positive,negative,n):
        super().__init__(positive,negative,n)
        self.original_cache=[]
        self.cache_kind='greedy'

    def reply(self,price):
        self.original_cache=[]
        self.cache_kind='greedy'
        return super().reply(price)

    def _row(self,coefficients,dprev,price):
        answer=super()._row(coefficients,dprev,price)
        support=[i for i,c in enumerate(coefficients) if c]
        side=1 if support[0]<self.n else -1
        offset=0 if side==1 else self.n
        assert all(offset<=j<offset+self.n for j in support)
        # Multiplication by sign(dprev), not its possibly huge magnitude,
        # keeps precisely the same original row-space membership.
        original=tuple(signed(dprev)*coefficients[offset+j] for j in range(self.n))
        self.original_cache.append({'side':side,'row':original,'kind':self.cache_kind})
        return answer


class RecodedCachedCalibration(CachedCalibration):
    """Stage16 logarithmic precision and actual Stage17 ShortAnswers parameters.

    This driver is deliberately restricted to traces whose visited nonzero
    minors are powers of two. General non-dyadic/minor cancellation traces
    are not claimed to be covered by this specialization.
    """
    def __init__(self,positive,negative,n):
        super().__init__(positive,negative,n)
        self.eps,accuracy,grid=precision(n)
        self.cutoff=-dyadic_log(grid)
        self.precision=-dyadic_log(accuracy)
        d=2*n
        size=((d+1)**(7*d*d+8)-1).bit_length()+1
        k=(2*n*(self.cutoff+5)*(1<<self.cutoff)-1).bit_length()
        self.q=1<<((4*size*(1<<k)-1).bit_length())
        ac=(1<<k)*(size+4)*self.q
        self.mtype=(size+1)*ac**(size+1)
        self.engine=ShortAnswers((),self.q,self.mtype)
        self.proxy_pairs={}
        self.parameter_summary={'n':n,'D':size,'K':k,'q_bits':self.q.bit_length(),
                                'type_radius_bits':self.mtype.bit_length(),
                                'P':self.precision,'E':self.cutoff}

    def _request(self,magnitude):
        assert dyadic_log(magnitude) is not None,'unsupported non-dyadic request'
        try:
            old=super()._request(magnitude)
        except Restart:
            learned=super()._request(magnitude)
            self.engine=ShortAnswers((learned,),self.q,self.mtype)
            self.proxy_pairs.clear()
            raise
        new=self.engine.answer(old)
        assert new is not None and new.denominator==1
        self.proxy_pairs[old]=int(new)
        return int(new)

    def terminal_chart(self,price):
        _,initial=self.ask(price)
        pivots=list(initial)
        table,measured=[],list(self.last_proxies)
        self.cache_kind='terminal_basis'
        for j,anchor in enumerate(pivots):
            fixed=pivots[:j]+pivots[j+1:]
            coeff=cofactors(self.rows,fixed)
            top,row,proxies=self._row(coeff,F(1),price)
            side,logs=proxies
            i,t=anchor%self.n,top%self.n
            gap=(logs[t]-side*price[t])-(logs[i]-side*price[i])
            # This family keeps both identity bases stable at the two prices.
            assert gap<=1,'a pivot exchange would require a broader driver'
            table.append([v/row[anchor] for v in row])
            measured.append(proxies)
        assert all(table[i][s]==int(i==j) for i in range(self.n)
                   for j,s in enumerate(pivots))
        return table,tuple(pivots),measured


def normalize_nonnegative(row,target):
    if not row[target]:
        return None
    result=tuple(x/row[target] for x in row)
    return result if min(result)>=0 else None


def two_row_witness(u,v,target):
    """Exactly decide span{u,v} ∩ {x>=0, x_target=1} in O(N) scalar work."""
    if not u[target]:
        u,v=v,u
    if not u[target]:
        return None
    base=tuple(a/u[target] for a in u)
    direction=tuple(b-v[target]*a for a,b in zip(base,v))
    lower=upper=None
    for a,b in zip(base,direction):
        if not b:
            if a<0:
                return None
        elif b>0:
            value=-a/b
            lower=value if lower is None else max(lower,value)
        else:
            value=-a/b
            upper=value if upper is None else min(upper,value)
    if lower is not None and upper is not None and lower>upper:
        return None
    q=max(F(0),lower) if lower is not None else F(0)
    if upper is not None:
        q=min(q,upper)
    result=tuple(a+q*b for a,b in zip(base,direction))
    assert result[target]==1 and min(result)>=0
    return result


def cached_certificate(cache,target,opposite_by_side,allow_pairs=True):
    """Return an original-space certificate, verified against its opposite basis."""
    checks=0
    for side in (1,-1):
        rows=[item['row'] for item in cache if item['side']==side]
        # Deduplication is for this reference; retaining duplicates changes no bound.
        rows=list(dict.fromkeys(rows))
        for row in rows:
            witness=normalize_nonnegative(row,target)
            checks+=1
            if witness is not None:
                assert all(dot(witness,z)==0 for z in opposite_by_side[side])
                return {'side':side,'kind':'one_cached_original_row','witness':witness,
                        'candidate_checks':checks}
        if allow_pairs:
            for u,v in combinations(rows,2):
                witness=two_row_witness(u,v,target)
                checks+=1
                if witness is not None:
                    assert all(dot(witness,z)==0 for z in opposite_by_side[side])
                    return {'side':side,'kind':'two_cached_original_rows','witness':witness,
                            'candidate_checks':checks}
    return None


def make_chart(g):
    r=len(g);n=r+len(g[0])
    positive=[[F(i==j) for j in range(r)]+list(row) for i,row in enumerate(g)]
    negative=[[-g[i][j] for i in range(r)]+[F(j==k) for k in range(n-r)]
              for j in range(n-r)]
    return positive,negative


def row_max_cache_price(cache_proxies,pivots,n,margin=4):
    """Use only cached positive cofactor proxy differences, not input scales.

    This implementation expects the current original basic table's identity
    columns to be the positive pivots. The uniform tail-width theorem in the
    accompanying note is the reason this proposal can be certified on its
    stated family; no universal progress claim is made.
    """
    r=len(pivots);basis=set(pivots)
    # terminal_chart appends its complete fundamental rows after the greedy
    # prefix.  Use that last table: a general greedy prefix need not already
    # be the full fundamental tableau, even when this example's two coincide.
    rows=[logs for side,logs in cache_proxies if side==1][-r:]
    assert len(rows)==r
    price=[0]*n
    for anchor,logs in zip(pivots,rows):
        tails=[value-logs[anchor] for j,value in logs.items() if j not in basis]
        if tails:
            price[anchor]=-max(tails)-margin
    shift=price[pivots[0]]
    return tuple(int(x-shift) for x in price)


def mixed_base():
    return [list(map(F,row)) for row in (
        ('-1/128','-1/16','1/4096','1/512'),
        ('1/64','-1/64','-1/32','1/16'),
        ('1/16','1/128','-1/1024','-1/1024'),
        ('-1/64','1/8','1/64','-1/512'))]


def mixed_case():
    n,r=8,4
    eps,accuracy,grid=precision(n)
    E=-dyadic_log(grid)
    length=E+20
    exponents=(0,0,length,length)
    base=mixed_base()
    g=[[pow2(-exponents[i])*x for x in row] for i,row in enumerate(base)]
    positive,negative=make_chart(g)
    # A strict original witness exists; it is used only to audit the result.
    x=[F(c)*pow2(s) for c,s in zip((1,2,4,8),exponents)]
    strict=tuple(x+[sum(x[i]*g[i][j] for i in range(r)) for j in range(r)])
    assert min(strict)>0 and all(dot(strict,v)==0 for v in negative)
    cal=RecodedCachedCalibration(positive,negative,n)
    cold,pivots,seen=cal.terminal_chart((0,)*n)
    assert pivots==tuple(range(r))+tuple(range(n+r,2*n))
    original_cache=list(cal.original_cache)
    opposite={1:negative,-1:positive}
    assert cached_certificate(original_cache,0,opposite) is None
    # No pair of original positive fundamental rows can cover any coordinate:
    # their identity columns force their two coefficients nonnegative.
    pair_checks=0
    for i,j in combinations(range(r),2):
        assert two_row_witness(positive[i],positive[j],i) is None
        assert two_row_witness(positive[i],positive[j],j) is None
        pair_checks+=2
    seed_results=[]
    for seed in ([F(1)]*r,[1/max(map(abs,row)) for row in g]):
        found=graph_support(g,seed)
        assert not any(found)
        seed_results.append([str(v) for v in found])
    dual_g=[[-g[i][j] for i in range(r)] for j in range(r)]
    assert complementary_signs(g) is None and complementary_signs(dual_g) is None
    short=[row[:n] for row in cold[:r]]
    assert exact_diagonal_chart(positive,short,pivots[:r],n) is None
    assert rank_one_factors(positive,short) is None
    rank_error=len(independent_rows([[a-b for a,b in zip(row,approx)]
                                    for row,approx in zip(positive,short)]))
    assert rank_error==2
    maxima=box_maxima(short,-eps,F(2))
    cold_labels=tuple(1 if a>=F(1,4) else -1 for a in maxima)
    assert cold_labels[0]==-1
    price=row_max_cache_price(seen,pivots[:r],n)
    assert price==(0,0,length,length-1,0,0,0,0)
    final,final_pivots,seen_final=cal.terminal_chart(price)
    assert final_pivots==pivots
    short_final=[row[:n] for row in final[:r]]
    diagonal=exact_diagonal_chart(positive,short_final,final_pivots[:r],n)
    assert diagonal is not None
    # Exact short LP coverage, then transfer to the original scale.
    signs=chart_signs(positive,negative,final,final_pivots,n)
    assert signs==(1,)*n
    final_maxima=box_maxima(short_final,-eps,F(2))
    final_labels=tuple(1 if a>=F(1,4) else -1 for a in final_maxima)
    assert all(old==new for old,new in cal.proxy_pairs.items())
    return {'dimension':n,'rank':r,'base_G':[[str(x) for x in row] for row in base],
            'row_scale_exponents':list(exponents),'parameters':cal.parameter_summary,
            'precision_scope':'Stage16 stable-basis reduced precision; the same L=59 input is already exact at the original-paper cutoff 640006.',
            'original_paper_cutoff':10000*n*n+6,
            'maximum_within_row_log_width':max(max(dyadic_log(abs(z)) for z in row)-min(dyadic_log(abs(z)) for z in row) for row in g),
            'candidate_radius_used':False,
            'prices':[[0]*n,list(price)],'calibration_restarts':cal.restarts,
            'first_labels':list(cold_labels),'second_labels':list(final_labels),
            'first_positive_slot_maxima':[str(x) for x in maxima],
            'second_positive_slot_maxima':[str(x) for x in final_maxima],
            'same_positive_and_negative_identity_pivots':True,
            'first_cached_one_or_two_row_exit':False,'all_positive_row_pair_checks':pair_checks,
            'unit_and_inverse_rowmax_gain_supports':seed_results,
            'one_sided_elimination_can_start':False,
            'initial_exact_diagonal_chart':False,'initial_difference_rank':rank_error,
            'second_exact_diagonal_chart':True,'certified_original_signs':list(signs),
            'strict_audit_witness_coefficients':[
                {'integer_coefficient':c,'binary_exponent':e} for c,e in zip((1,2,4,8),exponents)],
            'strict_audit_witness_tail':[str(z) for z in strict[r:]],
            'proxy_pairs':[[a,b] for a,b in sorted(cal.proxy_pairs.items())],
            'visited_minor_restriction':'Every actually requested nonzero minor is dyadic; both prices keep the identity bases and terminal stability, so the specialized calibrator covers the entire stated trace.',
            'scope':'The initial chart defeats the listed certificate filters, but cached row-max repricing restores an exact short chart. This is a proved row-width family, not a universal selector guarantee.'}


def stage18_cold_exits():
    result=[]
    for lengths in ([8,20],[8,1000],[8,8,32],[8,12,40]):
        positive,negative=ray_instance(lengths)
        n=len(positive[0])
        cal=CachedCalibration(positive,negative,n)
        out,pivots=cal.ask((0,)*n)
        found=cached_certificate(cal.original_cache,0,{1:negative,-1:positive})
        assert found is not None and found['side']==1
        result.append({'lengths':lengths,'dimension':n,'price':[0]*n,
                       'exit_before_any_nonzero_quote':True,'certificate_kind':found['kind'],
                       'source':'original cofactor numerators retained before rounding',
                       'candidate_checks':found['candidate_checks'],
                       'positive_support':[j for j,x in enumerate(found['witness']) if x],
                       'witness_dyadic_logs':[None if not x else dyadic_log(x) for x in found['witness']],
                       'original_orthogonality_verified':True,
                       'calibration_restarts':cal.restarts})
    return result


def interval_checks():
    # Includes negative coefficient combinations and a feasible singleton interval.
    examples=[((1,-1),(0,1),0,(1,0)),
              ((1,1),(1,-1),0,(1,1)),
              ((1,-2),(1,-1),0,(1,0)),
              ((1,1,-1),(0,-1,1),0,(1,0,0)),
              ((0,1),(0,-1),0,None),
              ((1,-1,0),(0,1,-1),0,None)]
    checks=[]
    for u,v,t,expect in examples:
        got=two_row_witness(tuple(map(F,u)),tuple(map(F,v)),t)
        assert (got is None)==(expect is None)
        checks.append({'u':u,'v':v,'target':t,
                       'witness':None if got is None else [str(x) for x in got]})
    # An independent active-constraint reference in the two coefficient
    # variables: intersect target=1 with each coordinate=0.  A nonempty
    # normalized one-dimensional polyhedron has such an endpoint, unless
    # it is the full line, when a normalized original row already works.
    checked=0
    vectors=list(product((-1,0,1),repeat=3))
    for raw_u,raw_v,target in product(vectors,vectors,range(3)):
        u,v=tuple(map(F,raw_u)),tuple(map(F,raw_v))
        feasible=normalize_nonnegative(u,target) is not None or normalize_nonnegative(v,target) is not None
        for j in range(3):
            determinant=u[target]*v[j]-v[target]*u[j]
            if determinant:
                a,b=v[j]/determinant,-u[j]/determinant
                candidate=tuple(a*x+b*y for x,y in zip(u,v))
                assert candidate[target]==1 and candidate[j]==0
                feasible=feasible or min(candidate)>=0
        got=two_row_witness(u,v,target)
        assert (got is not None)==feasible
        checked+=1
    return {'examples':checks,'independent_active_constraint_cases':checked}


def main():
    p=argparse.ArgumentParser();p.add_argument('--out',default=str(Path(__file__).with_suffix('.json')))
    p.add_argument('--cold-only',action='store_true')
    args=p.parse_args()
    answer={'stage18_early_exits':stage18_cold_exits(),'interval_checks':interval_checks()}
    if not args.cold_only:
        answer['mixed_sign_trace']=mixed_case()
    Path(args.out).write_text(json.dumps(answer,indent=2)+'\n')
    print(json.dumps(answer,indent=2))

if __name__=='__main__':
    main()
