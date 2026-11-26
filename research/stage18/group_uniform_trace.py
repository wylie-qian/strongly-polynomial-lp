"""Independent actual-LP replay of refinement/restart quotient markets.

Uses the proposed state machine but the original cofactor calibrator and
label LP, and independently tracks a real circuit through every reset.
"""
from fractions import Fraction as F
from pathlib import Path
import argparse
import json
import sys
import time

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from group_uniform import GroupUniformSearch, group_demand, agrees
from long_history import ray_instance, verify_true_circuits, exact_quote
from symbolic_pool import SymbolicPool
from real_trace import ColdCalibration, label_lp


class ReferenceMarket:
    """Independent uniform virtual pools: support-by-support difference cells."""
    def __init__(self,n,radius,history):
        self.n,self.radius,self.history=n,radius,list(history)
        self.pools={s:SymbolicPool(radius,s,0,n,history) for s in (1,-1)}
    def followup_counts(self,price,labels):
        return tuple(SymbolicPool(self.radius,s,0,self.n,
                     [*self.history,(price,labels)]).count for s in (1,-1))


class ReferenceGroupUniformSearch(GroupUniformSearch):
    """Same state machine and same exact canonical market, independent integral."""
    def quote(self):
        if self.decision is not None or self.last_price is not None:
            raise ValueError("invalid quote state")
        if len(self.groups)>self.max_types:
            raise ValueError("refinement exceeded the fixed-type budget")
        n=1+len(self.groups)
        market=ReferenceMarket(n,self.radius,self.history)
        virtual=(0,)*n if not self.history else exact_quote(n,self.radius,self.history)[0]
        physical=[0]*self.dimension
        for value,group in zip(virtual[1:],self.groups):
            for j in group:
                physical[j]=value
        self.last_market,self.last_virtual_price=market,virtual
        self.last_price=tuple(physical)
        return self.last_price


def run(radius, lengths, max_types=5, limit=100, verbose=False, reference=False):
    positive,negative=ray_instance(lengths)
    n,rank=len(positive[0]),len(positive)
    assert max(lengths)<radius
    cal=ColdCalibration(positive,negative,n)
    search_type=ReferenceGroupUniformSearch if reference else GroupUniformSearch
    search=search_type(n,radius,0,max_types=max_types)
    # A fixed genuine positive circuit through target zero.
    physical_demand=[None]*n
    physical_demand[0],physical_demand[rank]=0,-lengths[0]
    records=[]
    for _ in range(limit):
        if search.decision is not None or len(search.groups)>max_types:
            break
        groups_before=tuple(search.groups)
        true_before=group_demand(physical_demand,0,groups_before)
        start=time.monotonic()
        price=search.quote()
        virtual_price=search.last_virtual_price
        output,pivots=cal.ask(price)
        labels=label_lp(output,n,rank)
        assert agrees(physical_demand,price,labels,1)
        item=search.observe(labels)
        true_after=group_demand(physical_demand,0,search.groups)
        assert all(x is None or 1-radius<=x<=radius-1 for x in true_after)
        if item['event']=='refine_and_restart_without_filtering':
            assert len(search.groups)>len(groups_before)
            assert search.history==[]
            assert item['candidate_counts_after'] is None
        else:
            assert groups_before==tuple(search.groups)
            virtual_labels=(labels[0],*(labels[g[0]] for g in search.groups))
            assert agrees(true_before,virtual_price,virtual_labels,1)
            assert all(agrees(true_after,p,z,1) for p,z in search.history)
            assert item['candidate_counts_after'][0]>0
            assert F(item['pair_retention'])<=F(1,4)
        item={**item,'pivots':pivots,'true_virtual_demand_before':true_before,
              'true_virtual_demand_after':true_after,
              'true_circuit_preserved':True,'seconds':round(time.monotonic()-start,4)}
        records.append(item)
        if verbose:
            print(json.dumps(item),flush=True)
    actual_check=verify_true_circuits(radius,lengths,
        [{'price':r['physical_price'],'labels':r['labels']} for r in records])
    expected=1
    assert search.decision in (None,expected)
    return {'algorithm':'uniform quotient, reset before filtering a mixed physical reply',
            'dimension':n,'radius':radius,'lengths':lengths,'max_types':max_types,
            'pricing_integrator':'independent support cells' if reference else 'fixed-type range-index cells',
            'calibration_cutoff':cal.cutoff,'calibration_restarts':cal.restarts,
            'refinement_restarts':search.refinement_restarts,
            'stable_quarter_cuts':search.stable_rounds,
            'actual_max_groups':max([1,*(len(r.get('groups_after',r['groups_before'])) for r in records)]),
            'status':'decided' if search.decision is not None else
                     'generic_fallback_required' if len(search.groups)>max_types else 'step_limit',
            'decision':search.decision,'verified_true_side':expected,
            'records':records,'true_circuit_audit':actual_check,
            'scope':'Actual cofactor calibration and label LP at original precision; the explicit radius covers all genuine circuits of this family, not the generic compressor bound. Direct original ray certificates are available throughout.'}


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--radius',type=int,default=64)
    p.add_argument('--lengths',type=int,nargs='+',default=[8,20])
    p.add_argument('--max-types',type=int,default=5)
    p.add_argument('--limit',type=int,default=100)
    p.add_argument('--out',default=None)
    p.add_argument('--reference',action='store_true')
    a=p.parse_args()
    result=run(a.radius,a.lengths,a.max_types,a.limit,True,a.reference)
    if a.out:
        Path(a.out).write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ('records','scope')},indent=2))

if __name__=='__main__':
    main()
