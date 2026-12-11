"""Exact 124/5 obstruction to the inherited local charge inequalities.
No simulation or assumptions about LP instances. See barrier.md for scope.
"""
from fractions import Fraction as Q


def verify():
    if not __debug__:
        raise RuntimeError('assertions required')
    # s counts all visible options including a pivot.
    rows = []
    for s in range(2,13):
        b = Q(62,5)
        cutoff = (b-s)/(2*b-s)
        start = Q(1,2*s)
        row = dict(options=s,boxes=0,bisections=0,depth=0)
        def cover(l,h,depth):
            assert 0 < l < h <= cutoff
            H = 1-(1-h)**s
            upper = (cutoff/l)**(62-5*s)*((1-cutoff)/(1-l))**62
            if H<=Q(1,2) or upper*(2*H-1)**5 < (4*H)**5:
                row['boxes'] += 1
                row['depth'] = max(row['depth'],depth)
                return
            row['bisections'] += 1
            m = (l+h)/2
            cover(l,m,depth+1)
            cover(m,h,depth+1)
        if start<cutoff:
            cover(start,cutoff,0)
            assert row['boxes']==row['bisections']+1
        rows.append(row)
    assert 13*5>62
    return dict(tree_floor='124/5',global_quote_floor_with_six_roots='154/5',
                mixed_floor_if_quote_price_at_least_six='184/5',
                boxes=sum(r['boxes'] for r in rows),geometry=rows)


if __name__=='__main__':
    print(verify())
