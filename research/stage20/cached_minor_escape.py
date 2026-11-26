"""True cold LP fixed point, then an exact whole-basis certificate escape.

The two zero prices are actual Stage16/17 cofactor calibrations.  The escape
uses original scalar elimination on the maximal minor already exposed by a
failed short-circuit transfer; it does not simulate a new calibrated quote.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import argparse
import json
import sys

ROOT=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(ROOT/'research/stage19'),str(ROOT/'research/stage18'),
              str(ROOT/'research/stage17'),str(ROOT/'research/stage16'),
              str(ROOT/'research/stage15')]
from certificate_histories import (RecodedCachedCalibration, make_chart,
                                  cached_certificate, row_max_cache_price)
from check_basis import precision, box_maxima
from real_trace import dyadic_log, pow2, exact_diagonal_chart
from check_frontier import graph_support, complementary_signs
from check_cactus import basis_tableau, determinant, independent_rows
from check_matrix_progress import dual_chart, short_proposal, verify_proposal
from rank_one_chart import rank_one_factors, exact_support
from block_intervals import dot
from group_uniform import agrees


BLOCK=((0,0,-4,16),(1,0,0,-16),(-1,1,0,0),(0,-1,1,0))
Z=(0,204,-24,-12)
HZ=(-96,192,204,-228)


def cycle_family(rank, length):
    assert rank>=4 and rank%4==0
    a,delta=F(1,16),pow2(-length)
    base=[[a*(int(i==j)-int(j==(i+1)%rank)) for j in range(rank)]
          for i in range(rank)]
    perturb=[[F(BLOCK[i%4][j%4]) if i//4==j//4 else F(0)
              for j in range(rank)] for i in range(rank)]
    assert all(not (b and e) for row,hr in zip(base,perturb) for b,e in zip(row,hr))
    matrix=[[b+delta*e for b,e in zip(row,hr)] for row,hr in zip(base,perturb)]
    return base,perturb,matrix,delta


def exact_negative_witness(matrix, delta):
    rank=len(matrix)
    y=tuple(1+delta*Z[j%4] for j in range(rank))
    image=tuple(dot(row,y) for row in matrix)
    expected=tuple(-F(3,4)*delta+delta*delta*HZ[i%4] for i in range(rank))
    assert image==expected and max(image)<0 and min(y)>0
    witness=tuple(-v for v in image)+y
    positive,_=make_chart(matrix)
    assert min(witness)>0 and all(dot(row,witness)==0 for row in positive)
    return witness


def cache_for_table(positive,negative):
    return [{'side':side,'row':tuple(map(F,row)),'kind':'fundamental'}
            for side,rows in ((1,positive),(-1,negative)) for row in rows]


def escape(positive,negative,columns):
    """No new log oracle: directly eliminate on an exposed original basis."""
    n=len(positive[0])
    table=basis_tableau(positive,columns)
    assert table is not None
    dual,dual_basis=dual_chart(table,columns,n)
    cache=cache_for_table(table,dual)
    found=cached_certificate(cache,0,{1:negative,-1:positive},allow_pairs=False)
    assert found is not None and found['side']==-1
    assert all(min(row)>=0 for row in dual)
    covering=tuple(sum(row[j] for row in dual) for j in range(n))
    assert min(covering)>0 and all(dot(row,covering)==0 for row in positive)
    return table,dual,dual_basis,found,covering


def small_calibrated_trace():
    n,rank=8,4
    eps,accuracy,grid=precision(n)
    E=-dyadic_log(grid);length=E+20
    base,perturb,matrix,delta=cycle_family(rank,length)
    positive,negative=make_chart(matrix)
    witness=exact_negative_witness(matrix,delta)
    cal=RecodedCachedCalibration(positive,negative,n)
    zero=(0,)*n
    cold,pivots,measured=cal.terminal_chart(zero)
    expected_pivots=tuple(range(rank))+tuple(range(n+rank,2*n))
    assert pivots==expected_pivots
    short=[row[:n] for row in cold[:rank]]
    short_positive,short_negative=make_chart(base)
    assert short==short_positive
    cold_cache=list(cal.original_cache)
    assert cached_certificate(cold_cache,0,{1:negative,-1:positive}) is None
    assert exact_diagonal_chart(positive,short,pivots[:rank],n) is None
    assert rank_one_factors(positive,short) is None
    assert len(independent_rows(perturb))==rank
    for data in (matrix,[[-matrix[i][j] for i in range(rank)] for j in range(rank)]):
        assert complementary_signs(data) is None
        for seed in ([F(1)]*rank,[1/max(map(abs,row)) for row in data]):
            assert not any(graph_support(data,seed))
    maxima=box_maxima(short,-eps,F(2))
    labels=tuple(1 if value>=F(1,4) else -1 for value in maxima)
    assert labels==(1,)*rank+(-1,)*rank
    proposed=row_max_cache_price(measured,pivots[:rank],n)
    assert proposed==zero
    repeat,repeat_pivots,repeat_measured=cal.terminal_chart(proposed)
    assert repeat==cold and repeat_pivots==pivots and repeat_measured==measured
    assert cal.original_cache==cold_cache
    assert all(old==new for old,new in cal.proxy_pairs.items())
    # A genuine short positive circuit through target zero exists, yet every
    # original positive certificate is impossible by the strict dual witness.
    proposal=short_proposal(short_positive,0,n)
    assert proposal is not None
    failed,bad_columns=verify_proposal(positive,proposal,0)
    assert failed is None and tuple(bad_columns)==tuple(range(rank,n))
    table,dual,dual_basis,found,covering=escape(positive,negative,bad_columns)
    assert all(table[i][j]<0 for i in range(rank) for j in range(rank))
    assert all(value<0 for row in table for value in row[:rank])
    assert exact_support(matrix)==[False]*n
    d=determinant(matrix)
    assert d<0
    return {
        'physical_dimension':n,'positive_rank':rank,
        'family':'G=(I-P_cycle)/16 + 2^(-L) H; C=row[I|G]',
        'H':BLOCK,'L':length,'parameters':cal.parameter_summary,
        'original_paper_cutoff':10000*n*n+6,
        'precision_scope':'Actual Stage16 stable-basis reduced precision. At original-paper E=640006 this same L=59 matrix is not truncated.',
        'actual_prices':[zero,proposed],'actual_labels':[labels,labels],
        'actual_pivots':[pivots,repeat_pivots],
        'positive_slot_maxima':maxima,
        'calibration_restarts':cal.restarts,'proxy_pairs':sorted(cal.proxy_pairs.items()),
        'one_or_two_cached_original_rows_exit':False,
        'both_gain_seeds_on_both_sides_exit':False,
        'both_one_sided_eliminations_exit':False,
        'cold_exact_diagonal_chart':False,'cold_error_rank':rank,
        'row_max_repeat_table_identical':True,'row_max_repeat_original_cache_identical':True,
        'new_original_row_span_dimension_on_repeat':0,
        'new_proxy_value_on_repeat':False,
        'true_coordinate_sides':[-1]*n,
        'strict_original_negative_witness':witness,
        'short_circuit_zero_columns':proposal[0],
        'failed_original_maximal_minor_columns':bad_columns,
        'failed_original_minor':d,
        'escape_kind':'one direct original basis change, no third calibrated quote',
        'new_positive_basis':bad_columns,'new_negative_basis':dual_basis,
        'new_negative_fundamental_rows_nonnegative':True,
        'target_certificate':found['witness'],
        'combined_original_certificate_covers_all_coordinates':True,
        'combined_original_certificate':covering,
        'candidate_radius_scope':'No numerical candidate radius is required. For every valid published R>=2, explicit false-positive and negative candidate words survive the first zero reply, and the repeated reply deletes none.',
        'scope':'A real cold fixed point of the specified cheap filters and row-max rule, followed by an exact original-minor basis escape. It does not refute a solver that tries this escape immediately, or the full rank/codimension enumeration from Stage17.',
    }


def family_checks():
    cases=[]
    for rank in (4,8,12):
        n=2*rank
        _,_,grid=precision(n)
        length=-dyadic_log(grid)+20
        base,perturb,matrix,delta=cycle_family(rank,length)
        positive,negative=make_chart(matrix)
        original=exact_negative_witness(matrix,delta)
        error_norm=max(sum(map(abs,row)) for row in perturb)*delta
        assert error_norm<F(1,16*(rank-1))
        assert delta<=F(1,1024)
        assert len(independent_rows(perturb))==rank
        assert cached_certificate(cache_for_table(positive,negative),0,{1:negative,-1:positive}) is None
        for data in (matrix,[[-matrix[i][j] for i in range(rank)] for j in range(rank)]):
            assert complementary_signs(data) is None
            assert not any(graph_support(data,[F(1)]*rank))
            assert not any(graph_support(data,[1/max(map(abs,row)) for row in data]))
        table,dual,dual_basis,found,covering=escape(positive,negative,tuple(range(rank,n)))
        inverse=[row[:rank] for row in table]
        d=determinant(matrix)
        assert d<0 and all(x<0 for row in inverse for x in row)
        assert all(d*x>0 for row in inverse for x in row)
        cases.append({'dimension':n,'rank':rank,'L':length,
            'cofactor_positivity_norm_condition':True,'all_inverse_entries_negative':True,
            'perturbation_rank':rank,'cold_basic_single_and_pair_scan':False,
            'cold_gain_and_one_sided_elimination':False,
            'new_basis_one_row_target_exit':True,'new_basis_rows_cover_all_coordinates':True,
            'minimum_old_negative_basis_rows_in_any_nonzero_nonnegative_combination':rank,
            'calibration_executed_for_this_case':rank==4,
            'scope':'Original exact algebra checks. Only dimension 8 is actually calibrated; the larger cold-pivot and truncation statements are the separately stated family proof.'})
    return cases


def repeated_price_checks():
    """The no-progress statement is uniform in every legitimate radius R>=2."""
    n=8;zero=(0,)*n;labels=(1,)*4+(-1,)*4
    positive_word=(0,)+(None,)*(n-1)
    negative_word=(0,None,None,None,1,None,None,None)
    assert agrees(positive_word,zero,labels,1)
    assert agrees(negative_word,zero,labels,-1)
    checked=0
    # Small independent truth table, with every tie and absence.
    for dimension,radius in ((3,2),(4,2)):
        words=[(0,*tail) for tail in product((None,*range(1-radius,radius)),repeat=dimension-1)]
        for reply in product((-1,1),repeat=dimension):
            pools=[[word for word in words if agrees(word,(0,)*dimension,reply,side)]
                   for side in (1,-1)]
            if not all(pools):
                continue
            after=[[word for word in pool if agrees(word,(0,)*dimension,reply,side)]
                   for side,pool in zip((1,-1),pools)]
            assert pools==after
            P,M=map(len,pools);X,Y=map(len,after)
            assert F(1)-F(X,P)-F(Y,M)==-1
            checked+=1
    return {'valid_for_every_radius_at_least':2,
            'explicit_positive_survivor':positive_word,
            'explicit_negative_survivor':negative_word,
            'repeated_reply_pair_retention':'1',
            'old_positive_reply_direction_value':'-1',
            'anchored_descent_direction':[0,0,0,0,-1,-1,-1,-1],
            'independent_tie_and_absence_cases':checked,
            'no_global_compressor_radius_replaced':True}


def rational_data(value):
    if isinstance(value,F):return str(value)
    if isinstance(value,dict):return {k:rational_data(v) for k,v in value.items()}
    if isinstance(value,(list,tuple)):return [rational_data(v) for v in value]
    return value


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--out',default=str(Path(__file__).with_suffix('.json')))
    args=parser.parse_args()
    result=rational_data({'actual_trace':small_calibrated_trace(),
                          'arbitrary_rank_family_checks':family_checks(),
                          'repeat_guard':repeated_price_checks()})
    Path(args.out).write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':main()
