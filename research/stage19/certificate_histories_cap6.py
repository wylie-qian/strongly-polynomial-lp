"""Finite actual-LP prefix under a six-group budget, with explicit stopping.

The default reruns the independent support-cell price oracle for 13 rounds.
--from-log imports only already completed records from an interrupted longer
run, then repeats every actual calibration and all potential/witness checks.
It never turns an unfinished pricing call into a completed quote.
"""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'research/stage18'))
from group_uniform_trace import run
from long_history import ray_instance, verify_true_circuits
from real_trace import ColdCalibration, label_lp


def imported_prefix(path):
    records=[]
    for line in Path(path).read_text().splitlines():
        if line.startswith('{"round":'):
            records.append(json.loads(line))
    assert records and [r['round'] for r in records]==list(range(1,len(records)+1))
    positive,negative=ray_instance([8,8,32])
    cal=ColdCalibration(positive,negative,7)
    for row in records:
        out,pivots=cal.ask(tuple(row['physical_price']))
        assert list(label_lp(out,7,3))==row['labels']
        assert list(pivots)==row['pivots']
    return {'algorithm':'uniform quotient, reset before filtering a mixed physical reply',
            'dimension':7,'radius':64,'lengths':[8,8,32],'max_types':6,
            'pricing_integrator':'independent support cells',
            'calibration_cutoff':cal.cutoff,'calibration_restarts':cal.restarts,
            'records':records,'status':'research_budget_stopped_before_next_quote',
            'unfinished_quote_number':len(records)+1,'decision':None,
            'verified_true_side':1,
            'actual_max_groups':max(len(r.get('groups_after',r['groups_before'])) for r in records),
            'refinement_restarts':sum(r['event']=='refine_and_restart_without_filtering' for r in records),
            'stable_quarter_cuts':sum(r['event']!='refine_and_restart_without_filtering' for r in records),
            'true_circuit_audit':verify_true_circuits(64,[8,8,32],
                [{'price':r['physical_price'],'labels':r['labels']} for r in records]),
            'scope':'Completed exact canonical prices and actual original-precision LP replies only. The next expensive price was interrupted. An original ray certificate would exit at the first zero quote; this is a bare-market stress prefix.'}


def verify(result):
    old=json.loads((ROOT/'research/stage18/group_uniform_trace_7d_reference.json').read_text())
    records=result['records'];R=result['radius'];K=result['max_types']
    A=4*(2*R)**(2*K)
    for row in records:
        k=len(row['groups_before']);P,M=row['candidate_counts_before']
        assert row['weighted_virtual_potential_before']==A**(K-k)*P*M
        if row['event']=='refine_and_restart_without_filtering':
            new_k=len(row['groups_after'])
            assert new_k<=K and not row['requires_generic_fallback']
            fresh=(2*R)**new_k
            assert row['new_phase_initial_counts']==[fresh,fresh]
            after=A**(K-new_k)*fresh*fresh
        else:
            p,m=row['candidate_counts_after']
            after=A**(K-k)*p*m
        assert row['weighted_virtual_potential_after']==after
        assert 4*after<=row['weighted_virtual_potential_before']
        assert F(row['weighted_virtual_potential_retention'])==F(after,row['weighted_virtual_potential_before'])
    compare=min(len(old['records']),len(records))
    for a,b in zip(old['records'][:compare],records[:compare]):
        for key in ('physical_price','virtual_price','labels','groups_before','event',
                    'candidate_counts_before','candidate_counts_after','pivots'):
            assert a[key]==b[key],(a['round'],key)
    result['cap5_prefix_exactly_reproduced_rounds']=compare
    result['K6_weighted_quarter_steps']=len(records)
    result['certificate_first_solver_would_exit_at_round_one']=True
    return result


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--limit',type=int,default=13)
    parser.add_argument('--from-log')
    parser.add_argument('--out',default=str(Path(__file__).with_name('certificate_histories_cap6_trace.json')))
    args=parser.parse_args()
    result=imported_prefix(args.from_log) if args.from_log else run(64,[8,8,32],6,args.limit,True,True)
    verify(result)
    Path(args.out).write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({key:value for key,value in result.items() if key not in ('records','scope')},indent=2))


if __name__=='__main__':
    main()
