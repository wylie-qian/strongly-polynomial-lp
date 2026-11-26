"""Exact block-cycle embedding and a failed one-bad-minor certificate jump.

This file performs original-rational algebra only.  It does NOT run online
calibration on the 24-coordinate embedded instance or claim that its chosen
coarse table was obtained in an executed full calibration trace.
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import argparse
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from cached_minor_escape import (cycle_family,make_chart,cache_for_table,
    cached_certificate,basis_tableau,dual_chart,determinant,dot,
    graph_support,complementary_signs,rational_data)
from check_matrix_progress import cocircuit,verify_proposal


def embed(matrix,block_size,epsilon,a=F(1,16)):
    k=len(matrix);ell=block_size;rank=k*ell
    assert ell>=3 and all(len(row)==k for row in matrix)
    base=[[F(0)]*rank for _ in range(rank)]
    actual=[[F(0)]*rank for _ in range(rank)]
    for i in range(rank):
        bi,si=divmod(i,ell)
        for j in range(rank):
            bj,sj=divmod(j,ell)
            cycle=a*(int(si==sj)-int(sj==(si+1)%ell)) if bi==bj else F(0)
            hidden=epsilon*matrix[bi][bj] if sj==(si+2)%ell else F(0)
            assert not (cycle and hidden)
            base[i][j]=cycle
            actual[i][j]=cycle+hidden
    return base,actual


def image_transpose(matrix,x):
    return tuple(sum(x[i]*matrix[i][j] for i in range(len(matrix)))
                 for j in range(len(matrix[0])))


def block_sums(vector,ell):
    return tuple(sum(vector[i:i+ell]) for i in range(0,len(vector),ell))


def lifts_and_projections(matrix,ell,epsilon):
    """Check both linear identities on bases, hence on every real vector."""
    _,actual=embed(matrix,ell,epsilon)
    k=len(matrix);r=k*ell;checks=0
    for col in range(r):
        x=tuple(F(i==col) for i in range(r))
        z=block_sums(x,ell)
        assert block_sums(image_transpose(actual,x),ell)==tuple(epsilon*v for v in image_transpose(matrix,z))
        assert block_sums(tuple(-dot(row,x) for row in actual),ell)==tuple(-epsilon*dot(row,z) for row in matrix)
        checks+=2
    for col in range(k):
        z=tuple(F(i==col) for i in range(k))
        uniform=tuple(value/ell for value in z for _ in range(ell))
        expected=tuple(epsilon*value/ell for value in image_transpose(matrix,z) for _ in range(ell))
        assert image_transpose(actual,uniform)==expected
        expected_dual=tuple(-epsilon*dot(row,z)/ell for row in matrix for _ in range(ell))
        assert tuple(-dot(row,uniform) for row in actual)==expected_dual
        checks+=2
    return checks


def main_case():
    k,ell=4,3;r=k*ell;n=2*r
    _,_,inner,_=cycle_family(k,59)
    matrix=[[-v for v in row] for row in inner]
    epsilon=F(1,2**64)
    small_positive,small_negative=make_chart(matrix)
    small_inverse=[row[:k] for row in basis_tableau(small_positive,range(k,2*k))]
    assert all(x>0 for row in small_inverse for x in row)
    base,actual=embed(matrix,ell,epsilon)
    positive,negative=make_chart(actual)
    short_positive,_=make_chart(base)
    # y=z B is the all-ones small tail, hence z is strictly positive.
    z=tuple(sum(small_inverse[i][j] for i in range(k)) for j in range(k))
    assert image_transpose(matrix,z)==(F(1),)*k and min(z)>0
    x=tuple(value/ell for value in z for _ in range(ell))
    strict=x+image_transpose(actual,x)
    assert min(strict)>0 and all(dot(row,strict)==0 for row in negative)
    assert cached_certificate(cache_for_table(positive,negative),0,{1:negative,-1:positive}) is None
    # The chosen short positive circuit is supported on the first head block.
    zeros=tuple(range(ell,r))+tuple(range(r,r+ell-1))
    coarse_circuit=cocircuit(short_positive,zeros,n)
    assert coarse_circuit[0] and all(v/coarse_circuit[0]>=0 for v in coarse_circuit)
    assert {j for j,v in enumerate(coarse_circuit) if v}==set(range(ell))
    certificate,bad=verify_proposal(positive,(zeros,coarse_circuit),0)
    assert certificate is None
    assert set(bad)==set(range(ell,r))|set(range(r,r+ell))
    # The failed minor is nonsingular, so the proposed whole-basis change is real.
    assert determinant([[row[j] for j in bad] for row in positive])!=0
    records=[]
    cumulative_cache=[]
    for m in range(k+1):
        basis=tuple(range(m*ell,r))+tuple(range(r,r+m*ell))
        table=basis_tableau(positive,basis)
        assert table is not None
        dual,dual_basis=dual_chart(table,basis,n)
        current_cache=cache_for_table(table,dual)
        one=cached_certificate(current_cache,0,{1:negative,-1:positive},allow_pairs=False)
        two=cached_certificate(current_cache,0,{1:negative,-1:positive},allow_pairs=True)
        cumulative_cache.extend(current_cache)
        cumulative_one=cached_certificate(cumulative_cache,0,{1:negative,-1:positive},allow_pairs=False)
        cumulative_two=cached_certificate(cumulative_cache,0,{1:negative,-1:positive},allow_pairs=True)
        row_blocks=[sorted({j//ell for j,value in enumerate(row[:r]) if value}) for row in table]
        assert all(len(blocks)<=m+1 for blocks in row_blocks)
        if m<k:
            # Every earlier nested basis also contains these unconverted
            # original head columns.  Any one cached fundamental row has at
            # most one nonzero among them; two rows leave one of the >=3
            # heads zero.  The strictly positive inverse forbids that in a
            # nonzero nonnegative original vector.
            assert one is None and two is None
            assert cumulative_one is None and cumulative_two is None
        records.append({'converted_visible_cycle_blocks':m,'positive_basis':basis,
            'new_positive_row_original_head_blocks':row_blocks,
            'single_row_target_certificate':None if one is None else one['side'],
            'two_row_target_certificate':None if two is None else two['side'],
            'cumulative_single_row_target_certificate':None if cumulative_one is None else cumulative_one['side'],
            'cumulative_two_row_target_certificate':None if cumulative_two is None else cumulative_two['side'],
            'cumulative_cached_rows_before_deduplication':len(cumulative_cache),
            'target_still_uncovered_by_the_tested_rows':two is None})
    final=basis_tableau(positive,range(r,n))
    assert all(v>0 for row in final for v in row[:r])
    assert records[-1]['single_row_target_certificate']==1
    all_rows=tuple(sum(row[j] for row in final) for j in range(n))
    assert min(all_rows)>0 and all(dot(row,all_rows)==0 for row in negative)
    return {'small_dimension':2*k,'hidden_matrix_rank':k,'cycle_block_size':ell,
        'large_positive_rank':r,'large_physical_dimension':n,
        'inner_cycle_exponent':59,'embedding_exponent':64,
        'definition':'G=a I_k tensor (I_ell-P_ell)+epsilon B tensor P_ell^2; a=1/16',
        'B':'negative of the four-dimensional cycle_family(4,59) matrix',
        'linear_projection_and_uniform_lift_checks':lifts_and_projections(matrix,ell,epsilon),
        'small_inverse_strictly_positive':True,'large_inverse_strictly_positive':True,
        'every_nonzero_positive_witness_meets_every_hidden_head_block':True,
        'strict_true_positive_certificate_exists':True,
        'short_model_target_circuit_support':list(range(ell)),
        'failed_original_minor_columns':bad,
        'first_bad_minor_is_a_valid_new_basis':True,
        'first_bad_minor_single_or_pair_certificate_exit':False,
        'successive_block_merge_records':records,
        'final_full_tail_basis_covers_all_coordinates':True,
        'online_calibration_executed':False,
        'scope':'Exact original-number algebra and a coarse-chart model. It shows that one erroneous-minor basis change need not increase certified support, and that block-cycle merging can retain an arbitrary smaller LP. This is not a complexity lower bound or an executed large-LP calibration history.'}


def main():
    parser=argparse.ArgumentParser();parser.add_argument('--out',default=str(Path(__file__).with_suffix('.json')))
    args=parser.parse_args()
    result=rational_data(main_case())
    Path(args.out).write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':main()
