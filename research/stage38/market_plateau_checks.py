"""Stage 38 exact prototype: canonical directions and support-face phases.

Finite explicit markets only. Python standard-library Fraction throughout.
This checks the new structural proofs; it is not an implicit expert optimizer.
"""
from collections import deque
from fractions import Fraction as F
from pathlib import Path
import itertools,json,random,sys

# Standalone copies of the Stage 6/7 exact finite-market primitives.
# The new closure, face, cell-extrema, and obstruction routines follow below.
from dataclasses import dataclass

@dataclass(frozen=True)
class Expert:
    weight: F
    options: tuple

def utilities(expert, prices):
    out = {None: F(0)}
    for i, sign, bid in expert.options:
        assert sign in (-1, 1)
        key = (i, sign)
        val = F(bid) - sign * prices[i]
        out[key] = max(out.get(key, val), val)
    return out

def objective(experts, prices):
    return sum((e.weight * max(utilities(e, prices).values()) for e in experts), F(0))

def slot_key(slot):
    return (-1, 0) if slot is None else slot

def active_groups(experts, prices):
    weights = {}
    for e in experts:
        assert e.weight > 0
        values = utilities(e, prices)
        best = max(values.values())
        key = tuple(sorted((s for s, u in values.items() if u == best), key=slot_key))
        weights[key] = weights.get(key, F(0)) + e.weight
    return (list(weights), list(weights.values()))

def compatible(left, right, same):
    if same and None in left:
        return (None, None)
    for slot in left:
        if slot is not None:
            i, sign = slot
            opposite = (i, -sign)
            if opposite in right:
                return (slot, opposite)
    return None

def max_flow(capacity, source, sink):
    """Edmonds--Karp with exact rational capacities, including residual cut."""
    size = len(capacity)
    residual = [row[:] for row in capacity]
    total = F(0)
    while True:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v in range(size):
                if residual[u][v] > 0 and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            return (total, residual, set(parent))
        path = []
        v = sink
        while v != source:
            u = parent[v]
            path.append((u, v))
            v = u
        amount = min((residual[u][v] for u, v in path))
        for u, v in path:
            residual[u][v] -= amount
            residual[v][u] += amount
        total += amount

def payoff(slot, direction):
    return F(0) if slot is None else slot[1] * direction[slot[0]]

def all_directions(n):
    return list(itertools.product((-1, 0, 1), repeat=n))

def gain(experts, y, d):
    groups, weights = active_groups(experts, y)
    return sum((w * min((payoff(s, d) for s in group)) for w, group in zip(weights, groups)), F(0))

def steepest(experts, y):
    values = [(gain(experts, y, d), d) for d in all_directions(len(y))]
    delta = max((a for a, _ in values))
    return (delta, [d for a, d in values if a == delta])

def first_tie(experts, y, d):
    candidates = []
    for e in experts:
        vals = utilities(e, y)
        best = max(vals.values())
        g = min((payoff(s, d) for s, u in vals.items() if u == best))
        for s, u in vals.items():
            r = g - payoff(s, d)
            if u < best and r > 0:
                candidates.append((best - u) / r)
    return min(candidates)

def canonical(experts,y):
    delta,ds=steepest(experts,y)
    d=tuple(ds[0][i] if all(v[i]==ds[0][i] for v in ds) else 0 for i in range(len(y)))
    assert gain(experts,y,d)==delta
    return delta,d


def residual_allocation(experts,y):
    groups,weights=active_groups(experts,y)
    h,n,total=len(groups),len(y),sum(weights,F(0))
    source,sink=2*h,2*h+1
    cap=[[F(0) for _ in range(sink+1)] for _ in range(sink+1)]
    links={}
    for e in range(h):
        cap[source][e]=weights[e];cap[h+e][sink]=weights[e]
        for f in range(h):
            pair=compatible(groups[e],groups[f],e==f)
            if pair is not None:links[e,f]=pair;cap[e][h+f]=total
    flow,residual,reachable=max_flow(cap,source,sink)
    a=[{s:F(0) for s in group} for group in groups]
    for (e,f),(q,r) in links.items():
        amount=cap[e][h+f]-residual[e][h+f]
        a[e][q]+=amount/2;a[f][r]+=amount/2
    for e,part in enumerate(a):
        left=weights[e]-sum(part.values(),F(0));assert left>=0
        part[groups[e][0]]+=left
    group_index={frozenset(g):i for i,g in enumerate(groups)}
    individual=[]
    for e in experts:
        us=utilities(e,y);best=max(us.values())
        idx=group_index[frozenset(q for q,u in us.items() if u==best)]
        individual.append({q:e.weight*v/weights[idx] for q,v in a[idx].items() if v})
    p=[sum((part.get((i,1),0)-part.get((i,-1),0) for part in individual),F(0)) for i in range(n)]
    delta=total-flow
    assert sum(map(abs,p),F(0))==delta
    return delta,individual,p


def node(q):return 0 if q is None else q[1]*(q[0]+1)
def nodevalue(v,d):return F(0) if v==0 else (1 if v>0 else -1)*d[abs(v)-1]
def closure_direction(experts,y,a,p):
    n=len(y);edges=set()
    for e,part in zip(experts,a):
        us=utilities(e,y);best=max(us.values())
        active=[r for r,u in us.items() if u==best]
        for q,amount in part.items():
            assert amount>0 and us[q]==best
            for r in active:
                u,v=node(q),node(r)
                edges.add((u,v));edges.add((-v,-u))
    anchors={i+1 if v>0 else -(i+1) for i,v in enumerate(p) if v}
    reached=set(anchors);queue=deque(anchors)
    graph={u:[] for u in range(-n,n+1)}
    for u,v in edges:graph[u].append(v)
    while queue:
        for v in graph[queue.popleft()]:
            if v not in reached:reached.add(v);queue.append(v)
    consistent=0 not in reached and all(not(i in reached and -i in reached) for i in range(1,n+1))
    if not consistent:return None,reached,edges
    d=tuple(int(i in reached)-int(-i in reached) for i in range(1,n+1))
    assert all(nodevalue(u,d)<=nodevalue(v,d) for u,v in edges)
    return d,reached,edges


def slot_coeff(q,n):
    out=[F(0)]*n
    if q is not None:out[q[0]]=F(q[1])
    return tuple(out)
def bids(e):
    result={None:F(0)}
    for i,s,b in e.options:
        result[i,s]=max(result.get((i,s),F(b)),F(b))
    return result

def support_constraints(experts,a,n):
    """Compressed face: (q-r) dot z <= b_q-b_r, strongest same normal."""
    constraints={}
    for e,part in zip(experts,a):
        bs=bids(e)
        for q,amount in part.items():
            assert amount>0
            cq=slot_coeff(q,n)
            for r,br in bs.items():
                cr=slot_coeff(r,n)
                normal=tuple(x-y for x,y in zip(cq,cr))
                rhs=bs[q]-br
                constraints[normal]=min(constraints.get(normal,rhs),rhs)
    assert len(constraints)<=1+2*n+2*n+4*n*(n-1)//2
    return constraints


def feasible(z,constraints):return all(sum((a*x for a,x in zip(normal,z)),F(0))<=rhs for normal,rhs in constraints.items())

def solve_square(rows,rhs,n):
    mat=[list(a)+[b] for a,b in zip(rows,rhs)]
    for col in range(n):
        pivot=next((i for i in range(col,n) if mat[i][col]),None)
        if pivot is None:return None
        mat[col],mat[pivot]=mat[pivot],mat[col]
        v=mat[col][col];mat[col]=[x/v for x in mat[col]]
        for i in range(n):
            if i!=col:
                fac=mat[i][col];mat[i]=[x-fac*y for x,y in zip(mat[i],mat[col])]
    return tuple(mat[i][-1] for i in range(n))


def certified_face_optimum(experts,y,a,p):
    """Exact tiny-instance vertex enumeration with an unrestricted dual certificate.

No artificial box is added. Accept a candidate only if a nonnegative conic
combination of tight constraint normals proves optimality on the entire face.
Faces without a vertex certificate found by this routine are skipped.
"""
    n=len(y);C=support_constraints(experts,a,n)
    normals=list(C)
    candidates=[]
    # For n<=3 in tests, all tested faces have a vertex optimum. Skip a face
    # without enough independent active normals rather than fabricate a bound.
    for rows in itertools.combinations(normals,n):
        z=solve_square(rows,[C[r] for r in rows],n)
        if z is None or not feasible(z,C):continue
        # Objective Phi|C has gradient -p. Minimize -p dot z, i.e. maximize p dot z.
        # A nonnegative combination of the tight <= normals equal to p proves
        # that z maximizes p dot x on the entire unbounded face.
        lam=solve_square(list(zip(*rows)),p,n)
        if lam is None or any(t<0 for t in lam):continue
        assert all(sum((lam[j]*rows[j][i] for j in range(n)),F(0))==p[i] for i in range(n))
        assert all(sum((v*x for v,x in zip(r,z)),F(0))==C[r] for r in rows)
        candidates.append((objective(experts,z),z,rows,lam))
    if not candidates:return None
    _,z,rows,lam=min(candidates)
    for e,part in zip(experts,a):
        us=utilities(e,z);best=max(us.values())
        assert all(us[q]==best for q in part)
    return z,C,rows,lam



def explicit_families():
    # Inclusion-maximal support forces a numerical-length zigzag, even for
    # three experts and two coordinates. Inclusion-minimal support takes one step.
    M=24
    bounce=[Expert(F(1),((0,1,M),)),Expert(F(1),((1,-1,-1),)),
            Expert(F(1),((1,1,0),))]
    y=[F(0),F(0)];trajectory=[]
    for k in range(M):
        delta,ds=steepest(bounce,y)
        rank=max(sum(c!=0 for c in d) for d in ds)
        maximal=[d for d in ds if sum(c!=0 for c in d)==rank]
        d=(1,1 if k%2==0 else -1)
        assert delta==1 and maximal==[d]
        assert first_tie(bounce,y,d)==1
        trajectory.append(d);y=[v+c for v,c in zip(y,d)]
    assert canonical(bounce,y)[0]==0
    assert canonical(bounce,[F(0),F(0)])==(F(1),(1,0))
    assert first_tie(bounce,[F(0),F(0)],(1,0))==M

    # The N-1 same-residual step bound is attained by one four-slot expert.
    chain=[Expert(F(1),tuple((i,1,4-i) for i in range(4)))]
    y=[F(0)]*4;chain_d=[]
    for k in range(4):
        delta,d=canonical(chain,y)
        assert delta==1 and d==tuple(int(i<=k) for i in range(4))
        assert first_tie(chain,y,d)==1
        chain_d.append(d);y=[v+c for v,c in zip(y,d)]
    assert canonical(chain,y)[0]==0

    # Uniform bid interval gives R strict residual phases for both rules.
    strict_examples=[]
    for R in (4,12,24):
        e=[Expert(F(1),((0,1,b),)) for b in range(1,R+1)]
        e.append(Expert(F(1,2),((0,-1,0),)))
        y=[F(0)]
        for k in range(R):
            delta,a,p=residual_allocation(e,y)
            assert delta==F(R-k)-F(1,2)
            assert canonical(e,y)==(delta,(1,)) and first_tie(e,y,(1,))==1
            result=certified_face_optimum(e,y,a,p)
            assert result is not None and result[0]==(F(k+1),)
            C=result[1]
            assert C[(F(1),)]==k+1 and C[(F(-1),)]==-k
            y=[F(k+1)]
        assert canonical(e,y)[0]==0
        strict_examples.append({'implicit_interval_end':R,'strict_phases':R})
    return {'maximal_support_zigzag':{'M':M,'steps':M,'minimal_support_steps':1},
            'sharp_constant_residual_chain':chain_d,'strict_phase_obstruction':strict_examples}


def dbm_close(n,bounds):
    D=[[None]*n for _ in range(n)]
    for i in range(n):D[i][i]=0
    for u,v,c in bounds:
        D[u][v]=c if D[u][v] is None else min(D[u][v],c)
    for k in range(n):
        for i in range(n):
            if D[i][k] is None:continue
            for j in range(n):
                if D[k][j] is None:continue
                c=D[i][k]+D[k][j]
                if D[i][j] is None or c<D[i][j]:D[i][j]=c
    if any(D[i][i]<0 for i in range(n)):return None
    return D


def profile_constraints(slots,y,shift,H):
    # Variable 0 is the outside anchor. Slot j has bid x_j+shift.
    # This retains exact active POSITION profiles, including repeated slots.
    k=len(slots);h=min(H)
    offset=[F(0)]+[F(shift)]*k
    payments=[F(0)]+[payoff(q,y) for q in slots]
    edges=[]
    for j in range(k+1):
        c=(payments[j]-offset[j])-(payments[h]-offset[h])
        if j in H:
            if c.denominator!=1:return None
            edges.extend([(h,j,int(c)),(j,h,-int(c))])
        else:
            # x_j-x_h<c, where differences are integral.
            edges.append((h,j,(c.numerator-1)//c.denominator))
    return edges


def cell_extrema_checks():
    rng=random.Random(2026120138)
    profiles=0;extrema=0
    for _ in range(80):
        k=rng.randint(1,3);N=rng.randint(1,3)
        slots=[(rng.randrange(N),rng.choice((-1,1))) for _ in range(k)]
        y=[F(rng.randint(-3,3),2) for _ in range(N)]
        shift=F(rng.randint(-2,2),2)
        bounds=[edge for j in range(1,k+1) for edge in ((0,j,2),(j,0,2))]
        bounds.extend((rng.randrange(k+1),rng.randrange(k+1),rng.randint(-1,3)) for _ in range(3))
        actual={}
        for xs in itertools.product(range(-2,3),repeat=k):
            x=(0,)+xs
            if not all(x[v]-x[u]<=c for u,v,c in bounds):continue
            us=[F(0)]+[x[j]+shift-payoff(slots[j-1],y) for j in range(1,k+1)]
            best=max(us);H=frozenset(j for j,u in enumerate(us) if u==best)
            actual.setdefault(H,[]).append(x)
        for mask in range(1,1<<(k+1)):
            H=frozenset(j for j in range(k+1) if mask>>j&1)
            extra=profile_constraints(slots,y,shift,H)
            D=None if extra is None else dbm_close(k+1,bounds+extra)
            assert (D is not None)==(H in actual)
            if D is None:continue
            profiles+=1
            off=[F(0)]+[shift]*k
            for q in H:
                for r in range(k+1):
                    val=F(-D[q][r])+off[q]-off[r]
                    expected=min(F(x[q]-x[r])+off[q]-off[r] for x in actual[H])
                    assert val==expected
                    # An exact shortest-path potential attains the minimum.
                    witness=tuple(-D[j][r]+D[0][r] for j in range(k+1))
                    assert witness in actual[H]
                    assert F(witness[q]-witness[r])+off[q]-off[r]==val
                    extrema+=1
    return {'cells':80,'nonempty_exact_position_profiles':profiles,
            'minimum_bid_differences_with_integer_witness':extrema,
            'all_profile_feasibility_compared_with_enumeration':True,
            'scope':'positive-support cell geometry only; no full historical wallet implementation'}

def run_checks():
    rng=random.Random(20261201038)
    stats={'markets':0,'first_tie_steps':0,'constant_delta_steps':0,'strict_drops':0,
           'closure_matches_canonical':0,'face_optimizations':0,'max_same_delta_steps':0}
    witness=None
    for _ in range(240):
        n=rng.randint(1,3)
        experts=[Expert(F(rng.randint(1,5),rng.randint(1,3)),tuple(
                 (rng.randrange(n),rng.choice((-1,1)),rng.randint(-5,6)) for _ in range(rng.randint(1,4))))
                 for _ in range(rng.randint(1,7))]
        y=[F(rng.randint(-4,4),2) for _ in range(n)]
        stats['markets']+=1
        delta,a,p=residual_allocation(experts,y)
        if delta and n<=2:
            result=certified_face_optimum(experts,y,a,p)
            if result is not None:
                z,C,rows,lam=result
                assert canonical(experts,z)[0]<delta
                stats['face_optimizations']+=1
        phase_y=y[:];phase_delta=delta;same_steps=0;phase_dirs=[]
        for k in range(30):
            delta,d=canonical(experts,y)
            if not delta:break
            current,rho,edges=closure_direction(experts,y,a,p)
            assert current==d
            stats['closure_matches_canonical']+=1
            t=first_tie(experts,y,d)
            z=[v+t*c for v,c in zip(y,d)]
            next_delta,next_d=canonical(experts,z)
            assert objective(experts,z)==objective(experts,y)-t*delta
            assert next_delta<=delta
            stats['first_tie_steps']+=1
            phase_dirs.append(d)
            if next_delta==delta:
                current_next,rho_next,edges_next=closure_direction(experts,z,a,p)
                assert current_next==next_d
                assert rho<rho_next
                assert all(v==0 or next_d[i]==v for i,v in enumerate(d))
                assert sum(v!=0 for v in d)<sum(v!=0 for v in next_d)
                same_steps+=1;stats['constant_delta_steps']+=1
                assert same_steps<=n-1
                if witness is None or same_steps>len(witness['directions'])-1:
                    witness={'experts':[{'weight':e.weight,'options':e.options} for e in experts],
                             'phase_start':phase_y,'delta':delta,'directions':phase_dirs+[next_d]}
            else:
                stats['strict_drops']+=1
                stats['max_same_delta_steps']=max(stats['max_same_delta_steps'],same_steps)
                delta,a,p=residual_allocation(experts,z)
                phase_y=z[:];phase_delta=delta;same_steps=0;phase_dirs=[]
            y=z
        else:raise AssertionError('30-step diagnostic cap reached')
    report={'arithmetic':'fractions.Fraction','checks':stats,'plateau_example':witness,'explicit_families':explicit_families(),'cell_extrema':cell_extrema_checks(),
            'proved_in_notes_not_by_tests':['canonical closure and rank progress','strict residual drop after support-face minimization'],
            'not_claimed':['dimension-only number of strict residual phases','full implicit wallet/profile integration and total cost','new whole-LP exponent']}
    path=Path(__file__).with_name('market_plateau_checks.json')
    path.write_text(json.dumps(report,default=str,indent=2)+'\n')
    print(json.dumps(report,default=str,indent=2))
if __name__=='__main__':run_checks()
