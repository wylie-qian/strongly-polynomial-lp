"""A folding family for the orthogonal continuation path."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage45.reflection import F, anchor, dot, reflection, chamber, affine_space


def instance(k):
    # Coordinates in the order u_0,...,u_k, slack0, (slack_i+,slack_i-)
    # for 1<=i<=k, cap and target. Centered coordinates obey H d=0.
    assert k>=1
    a = 2**(2*k+9)
    K = tuple(16**(k+1-i) for i in range(k+1))
    n = 3*k+4
    H = []
    def row(terms):
        H.append(tuple(F(terms.get(i,0)) for i in range(n)))
    row({0:F(1,K[0]), k+1:-(a-1), n-1:-a})
    for i in range(1,k+1):
        for j,s in enumerate((1,-1)):
            row({i:F(1,K[i]),i-1:F(-2*s,K[i-1]),k+2*i+j:-(7+3*s),n-1:-8})
    row({n-2:2,n-1:1})
    return tuple(H),n,a,K


def knots(k):
    H,n,a,K=instance(k)
    patterns=set()
    for j in range(2**k):
        h=1+F(2*j+1,a*2**(k+1))
        x=[1+a*(h-1)]
        sign=[]
        for i in range(k):
            y=2*x[-1]-3
            assert y
            sign.append(1 if y>0 else -1)
            x.append(1+abs(y)+8*(h-1))
        assert all(1<=u<=3 for u in x)
        X=[1+t*weight for t,weight in zip(x,K)]+[F(0)]
        for i in range(1,k+1):
            X.extend((x[i]-1-s*(2*x[i-1]-3)-8*(h-1))/(7+3*s) for s in (1,-1))
        X.extend((1-h/2,1+h))
        assert min(X)>=0 and all(dot(row,[u-1 for u in X])==0 for row in H)
        assert sum(u==0 for u in X)==k+1
        patterns.add(tuple(sign))
    assert len(patterns)==2**k
    return len(patterns)


def trace(k):
    H,n,_,_=instance(k)
    G,L=reflection(H,n)
    seen=set()
    s=[1]*n
    corners=set()
    while True:
        assert tuple(s) not in seen
        seen.add(tuple(s))
        if s[k+1]==-1 and min(s[:k+1])==1 and min(s[-2:])==1 and all(
                s[k+2*i]!=s[k+2*i+1] for i in range(1,k+1)):
            corners.add(tuple(s[k+2*i] for i in range(1,k+1)))
        j,w=chamber(G,L,s,n-1)
        if j is None or (w[-1]>0 and min(w)>=0):
            assert w[-1]>0 and min(w)>=0 and s[-1]<0
            break
        s[j]*=-1
    assert len(corners)==knots(k)
    assert anchor(H,n,n-1,budget=0)[0]==-1
    tag,g,r=anchor(H,n,n-1,guard=False)
    assert tag==-1
    return dict(paired=r,guarded=0,k=k,dimension=n,chambers=len(seen),distinct_folds=len(corners))


def glued(k,eps,split=False):
    """Two copies glued at the target. eps relaxes each lower bound separately."""
    H,n,a,K=instance(k)
    H=tuple(r[:-1]+tuple(-eps*int(i==j) for j in range(len(H)-1))+(r[-1],)
            for i,r in enumerate(H))
    if split:
        # Replace the single cap by two coordinates whose deviations sum to -h.
        i=n-2
        H=tuple(r[:i]+(r[i]/2,r[i]/2)+r[i+1:] for r in H)
    n=len(H[0])
    U=affine_space([(*r,0) for r in H],n)[1]
    Z=(0,)*(n-1)
    M=tuple(r[:-1]+Z+(r[-1],) for r in H)+tuple(Z+r for r in U)
    return M,2*n-1


if __name__=='__main__':
    for k in range(1,6):
        print(trace(k),flush=True)
