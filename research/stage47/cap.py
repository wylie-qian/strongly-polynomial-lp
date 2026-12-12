"""Sharp worst-case one-step transfer for capped rewards on independent menus."""
from math import comb
from fractions import Fraction as Q
from itertools import product


def law(k, d, z):
    Z = 1+(z*z-1)*d
    V = z*z/Z
    p = V*d
    assert 0 < d < p < 1
    for j in reversed(range(k+1)):
        a = comb(k,j)*d**j*(1-d)**(k-j)
        b = comb(k,j)*p**j*(1-p)**(k-j)
        assert b/a == V**j/Z**(k-j)
        yield a,b


def worst(k,d,z,budget):
    """Minimize E_parent f under E_child f>=budget and 0<=f<=1.
    A dual threshold gives a lower bound meeting the fractional greedy solution.
    """
    pairs = list(law(k,d,z))
    assert sum(a for a,b in pairs) == sum(b for a,b in pairs) == 1
    assert 0 < budget <= 1
    left = budget
    rewards = []
    for a,b in pairs:
        if left:
            dual = a/b
        f = min(1,left/b)
        rewards.append(f)
        left -= f*b
    assert not left
    cost = sum(f*a for f,(a,b) in zip(rewards,pairs,strict=True))
    assert cost == dual*budget-sum(max(0,dual*b-a) for a,b in pairs)
    assert cost < budget or budget == 1
    return cost,rewards


def audit(d,z):
    samples = []
    for k,r in product((6,7),(Q(1,100000),Q(1,1000),Q(1,100),Q(1,10),Q(1,2),Q(1))):
        cost,f = worst(k,d,z,r)
        samples.append(dict(slots=k, required=str(r), parent=str(cost), ratio=str(r/cost)))
    # A common event across all children. Even an arbitrarily large fixed
    # number of pointwise contributions cannot restore the same capped promise.
    k = 7
    p = z*z*d/(1+(z*z-1)*d)
    target = p**k
    cost,f = worst(k,d,z,target)
    assert f == [1]+[0]*k and cost == d**k
    assert all([min(1,n*x) for x in f] == f for n in (1,2,40835,10**6))
    return dict(all_high=dict(parent=str(cost), child=str(target),
                common_event_ratio=str(target/cost)), samples=samples)
