"""Certify a proposed batch of affine signs by exact, nonnegative Gram sums."""

from collections import Counter, defaultdict
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage28.threshold_audit import cold_root


def sign(value):
    return (value > 0) - (value < 0)


def centered(value, modulus):
    residue = value % modulus
    return residue-modulus if 2*residue > modulus else residue


def dot(form, values):
    return sum(coefficient*values[index] for index, coefficient in form)


def difference(left, right):
    counts = Counter(dict(left))
    counts.subtract(dict(right))
    return tuple((index, coefficient) for index, coefficient in sorted(counts.items()) if coefficient)


def gram_accepts(rows, prefix):
    # The wide scalar expression below is xᵀGx; its entries have one
    # common bit prefix. The paper's bit bound uses blocked rectangular
    # multiplication for Gx. These fixtures use exact Python integers.
    gram = Counter()
    for form, claimed in rows:
        row = (*form, (len(prefix), -claimed))
        for i, a in row:
            for j, b in row:
                gram[i,j] += a*b
    x = (*prefix, 1)
    product = [0]*len(x)
    for (i,j), coefficient in gram.items():
        product[i] += coefficient*x[j]
    quadratic = sum(a*b for a,b in zip(x, product, strict=True))
    assert quadratic >= 0
    return quadratic == 0


def certify_batch(atoms, forms, block, modulus=65537):
    bound = max((sum(abs(v) for _,v in row) for row in forms), default=0)
    assert block > 0 and modulus > 2*bound+1
    width = max((abs(x).bit_length() for x in atoms), default=0)+1
    high = ((width + block-1)//block)*block
    shifts = list(range(high, -1, -block))
    # Convert once to signed, little-endian blocks. Later comparisons read
    # individual digits or small residues, including for negative inputs.
    radix = 1 << block
    digits = {t: [] for t in shifts[1:]}
    top = []
    for atom in atoms:
        # A binary string gives linear-time access to the low bits even when
        # the highest set bit is far above the comparison's decisive block.
        bits = format(atom % (1 << high), f'0{high}b')
        for offset, t in enumerate(shifts[1:]):
            digits[t].append(int(bits[offset*block:(offset+1)*block], 2))
        top.append(-int(atom < 0))
    residues = {high: tuple(x % modulus for x in top)}
    for t in shifts[1:]:
        residues[t] = tuple((a*(radix % modulus)+digit) % modulus
                            for a, digit in zip(residues[t+block], digits[t], strict=True))
    claims, groups = [], defaultdict(list)
    for row in forms:
        mass = sum(abs(v) for _,v in row)
        old = centered(dot(row,residues[high]),modulus)
        for t in shifts[1:]:
            current = centered(dot(row,residues[t]),modulus)
            if abs(current) > mass:
                groups[t+block].append((row,old))
                piece = dot(row, digits[t])
                transition = (old << block)+piece
                assert abs(transition) > mass
                claims.append(sign(transition))
                break
            old = current
        else:
            groups[0].append((row,old))
            claims.append(sign(old))
    for t, group in groups.items():
        if not gram_accepts(group, tuple(x >> t for x in atoms)):
            return None
    return claims


def sorting_fixture(atoms, forms, block, modulus=65537):
    # Fixed compare-exchange layers; goods from two unrelated keys may
    # meet in a comparator. Equal sums keep their original sort indices.
    n = len(forms)
    assert n and n & (n-1) == 0
    order, stats = list(range(n)), Counter()
    span = 2
    while span <= n:
        stride = span//2
        while stride:
            pairs = [(i, i^stride) for i in range(n) if i < (i^stride)]
            requests = [difference(forms[order[i]], forms[order[j]]) for i,j in pairs]
            claims = certify_batch(atoms, requests, block, modulus)
            if claims is None:
                claims = [sign(dot(row, atoms)) for row in requests]
                stats['rejected_layers'] += 1
            else:
                stats['certified_layers'] += 1
            for (i,j), result in zip(pairs, claims, strict=True):
                a, b = order[i], order[j]
                result = result or sign(a-b)
                if (i & span == 0 and result > 0) or (i & span != 0 and result < 0):
                    order[i], order[j] = b,a
            stats['comparisons'] += len(requests)
            stride //= 2
        span *= 2
    assert order == sorted(range(n), key=lambda i: (dot(forms[i],atoms),i))
    return dict(stats)


def checks():
    rng = Random(30304)
    stress = Counter()
    for width in (21, 149, 1049, 4099):
        a = [rng.getrandbits(width)*rng.choice((-1,1)) for _ in range(17)]
        a.extend((0,a[3],a[5]+1,-a[7],-a[8]+a[2]))
        rows = [((3,1),), ((18,1),), ((5,1),), ((19,1),)]
        for _ in range(124):
            ids = rng.sample(range(len(a)), 4)
            rows.append(tuple((i,rng.choice((-1,1))) for i in sorted(ids)))
        stress.update(sorting_fixture(a,rows, 19))
    # All boundaries alias zero for the first word. The exact quadratic
    # rejects, including when the two mistakes have opposite signs.
    p = 65537
    bad = (p << 216, 0, -(p << 216), 1)
    aliases = [((0,1),), ((2,1),)]
    assert certify_batch(bad,aliases,36,p) is None
    assert not gram_accepts([(row,0) for row in aliases], bad)
    assert sum(dot(row,bad) for row in aliases) == 0
    guarded = sorting_fixture(bad, [((j,1),) for j in range(4)],36,p)
    assert guarded.get('rejected_layers',0) > 0
    actual = cold_root(-1,7)
    hist = tuple(x for y in actual['prices'] for x in y)
    forms = [((i,1),) for i in range(len(hist))] + [(),((0,1),)]
    traced = sorting_fixture(hist, forms, 3)
    assert traced.get('rejected_layers',0)==0
    return {'integer_signs': dict(stress), 'paired_alias_rejection': guarded,
            'actual_history_ranked': traced, 'actual_prices': actual['prices'],
            'old_root': actual['root']}


if __name__ == '__main__':
    print(json.dumps(checks(),sort_keys=True))
