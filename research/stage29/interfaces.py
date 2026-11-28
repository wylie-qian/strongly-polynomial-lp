"""Propagate attainable nonnegative interface cones and lift witnesses to the raw LP."""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / 'research/stage16')]
from research.stage15.block_intervals import dot, solve_square
from research.stage15.check_cactus import independent_rows
from research.stage16.check_lp import echelon, kernel
from research.stage28.oracle import verify_original


@dataclass(frozen=True)
class Ray:
    value: tuple
    witness: tuple


class WideInterface(Exception):
    """The current tree has an attainable interface of dimension at least three."""


def negate(v):
    return tuple(-a for a in v)


def combine(weights, vectors):
    return tuple(dot(weights, coordinates) for coordinates in zip(*vectors, strict=True))


def mixed_ray(weights, rays):
    return Ray(combine(weights, [r.value for r in rays]),
               combine(weights, [r.witness for r in rays]))


def normalized(ray):
    scale = abs(next(a for a in ray.value if a))
    return Ray(tuple(x/scale for x in ray.value), tuple(x/scale for x in ray.witness))


def conic_witness(goal, rays, dimension):
    """Conic Carathéodory with nonnegative coefficients and exact equality."""
    for size in range(1, min(dimension, len(rays))+1):
        for subset in combinations(rays, size):
            rows = tuple(zip(*(r.value for r in subset), strict=True))
            pivots = independent_rows(rows)
            if len(pivots) != size:
                continue
            weights = solve_square([rows[i] for i in pivots], [goal[i] for i in pivots])
            if min(weights) >= 0 and all(dot(row, weights) == w for row, w in zip(rows, goal, strict=True)):
                return mixed_ray(weights, subset)
    return None


def planar_generators(candidates, ambient):
    # Canonicalize lineality and interior rays so rational sizes depend on the
    # raw interface, even for a long unbalanced column tree.
    rays = list({r.value: r for r in map(normalized, candidates)}.values())
    bas = echelon([r.value for r in rays], ambient)[1]
    dim = len(bas)
    if dim > 2:
        raise WideInterface
    if not rays:
        return []
    fixed = [tuple(v) for row in bas for v in (row, negate(row))]
    canonical = [conic_witness(v, rays, dim) for v in fixed]
    if all(r is not None for r in canonical):
        return canonical
    for ray in rays:
        opposite = conic_witness(negate(ray.value), rays, dim)
        if opposite is not None:
            inside = next(r for r in canonical if r is not None
                          and len(independent_rows([r.value, ray.value])) == 2)
            return [ray, opposite, inside]
    # A proper pointed cone in a plane has at most two extreme rays.
    for ray in rays.copy():
        others = [other for other in rays if other != ray]
        if conic_witness(ray.value, others, dim) is not None:
            rays = others
    assert len(rays) <= dim
    return rays


def restrict_sum(rays, orthogonal, ambient):
    """Intersect a conic sum of at most eight rays with the external span."""
    tests = [tuple(dot(row, ray.value) for ray in rays) for row in orthogonal]
    candidates = []
    for size in range(1, len(rays)+1):
        for support in combinations(range(len(rays)), size):
            relations = kernel([[row[j] for j in support] for row in tests], size)
            if len(relations) != 1:
                continue
            v = relations[0]
            if all(a < 0 for a in v):
                v = negate(v)
            if min(v) <= 0:
                continue
            ray = mixed_ray(v, [rays[j] for j in support])
            if any(ray.value):
                candidates.append(ray)
    return planar_generators(candidates, ambient)


def target_witness(h, n, target, layout, audit):
    """Find u>=0, Hu=0, u_target=1 or exhaust this side of the target."""
    columns = [tuple(row[j] for row in h) for j in range(n)]
    units = [tuple(F(j == i) for i in range(n)) for j in range(n)]
    if not any(columns[target]):
        return units[target]
    other = tuple(j for j in range(n) if j != target)
    if not other:
        return None

    def messages(indices):
        outside = [columns[j] for j in range(n) if j not in indices]
        orthogonal = kernel(outside, len(h))
        # Compute the actual cut dimension separately as a diagnostic.
        cut_rank = len(independent_rows([columns[j] for j in indices])) + len(independent_rows(outside))
        audit['max_cut_rank'] = max(audit['max_cut_rank'], cut_rank-len(independent_rows(columns)))
        if len(indices) == 1:
            j = indices[0]
            if any(columns[j]) and all(dot(row, columns[j]) == 0 for row in orthogonal):
                return [normalized(Ray(columns[j], units[j]))]
            return []
        k = len(indices)-1 if layout == 'prefix' else len(indices)//2
        child = messages(indices[:k]) + messages(indices[k:])
        result = restrict_sum(child, orthogonal, len(h))
        audit['max_rays'] = max(audit['max_rays'], len(result))
        for ray in result:
            assert min(ray.witness) >= 0
            assert ray.value == tuple(dot(row, ray.witness) for row in h)
            assert all(ray.witness[j] == 0 for j in range(n) if j not in indices)
            audit['raw_interface_checks'] += 1
        return result

    rays = messages(other)
    found = conic_witness(negate(columns[target]), rays, 2)
    if found is None:
        return None
    return tuple(a+b for a,b in zip(found.witness, units[target], strict=True))


def sparse_with_target(equations, witness, target):
    """Reduce the verified vector to an original circuit with its target fixed."""
    result = list(witness)
    while True:
        support = [j for j,x in enumerate(result) if x > 0 and j != target]
        directions = kernel([[row[j] for j in support] for row in equations], len(support))
        if not directions:
            return tuple(result)
        d = directions[0]
        if max(d) <= 0:
            d = negate(d)
        step = min(result[j]/a for j,a in zip(support,d,strict=True) if a > 0)
        for j,a in zip(support,d,strict=True):
            result[j] -= step*a


def solve_sides(h, n, target, layout, audit):
    dual = kernel(h, n)
    skipped = False
    for side, equations in ((1, h), (-1, dual)):
        try:
            witness = target_witness(equations, n, target, layout, audit)
        except WideInterface:
            skipped = True
            continue
        if witness is not None:
            witness = sparse_with_target(equations, witness, target)
            assert min(witness) >= 0 and witness[target] == 1
            assert all(dot(row, witness) == 0 for row in equations)
            support = [j for j,x in enumerate(witness) if x]
            assert len(kernel([[row[j] for j in support] for row in equations], len(support))) == 1
            return side, witness
    assert skipped, 'complementary spaces must certify one side'
    return None


def dense_chain(length, orientation):
    # Consecutive directed edges of lengths one and two, plus the target edge.
    edges = [(i,j) for i in range(length) for j in (i+1, i+2) if j <= length]
    edges.append((length, 0) if orientation == 1 else (0, length))
    dense = []
    for k in range(1, length+1):
        potential = [0, *((i+1)**k for i in range(1, length+1))]
        dense.append([F(potential[b]-potential[a])*F(2)**(37*j-91)
                      for j,(a,b) in enumerate(edges)])
    return dense


def checks():
    audit = {'max_cut_rank': 0, 'max_rays': 0, 'raw_interface_checks': 0}
    planar = [((1,0),(-1,0),(0,1)), ((1,0),(-1,0),(0,1),(0,-1)),
              ((3,2),(2,1),(1,0)), ((3,0),(-1,0)), ((2,1),), ()]
    for vectors, size in zip(planar, (3,4,2,2,1,0), strict=True):
        base = [Ray(tuple(map(F,v)),tuple(F(i == j) for i in range(len(vectors))))
                for j,v in enumerate(vectors)]
        compressed = planar_generators(base,2)
        assert len(compressed) == size
        assert all(conic_witness(ray.value, compressed, 2) is not None for ray in base)
        assert all(min(ray.witness) >= 0 and combine(ray.witness, [r.value for r in base]) == ray.value
                   for ray in compressed)
    records = []
    for size in (5, 8, 10):
        for sign in (1,-1):
            h = dense_chain(size, sign)
            n = len(h[0])
            assert all(x for row in h for x in row)
            local = dict.fromkeys(audit, 0)
            side, witness = solve_sides(h, n, n-1, 'prefix', local)
            assert side == sign and local['max_cut_rank'] <= 2
            rows = kernel(h,n)
            certificate = verify_original(rows, h, witness, side, n-1)
            records.append({'columns': n, 'side': side, 'certificate': certificate,
                            'support': sum(x>0 for x in witness), **local})
    rng = Random(2901)
    outcomes = {'checked': 0, 'fallback': 0, 'infeasible': 0, 'feasible': 0}
    for n in range(3, 11):
        for _ in range(8):
            rank = rng.randrange(1, n)
            h = [tuple(F(rng.randint(-2,2)) for _ in range(n)) for _ in range(rank)]
            target = rng.randrange(n)
            layout = rng.choice(('prefix', 'balanced'))
            result = solve_sides(h,n,target,layout,audit)
            if result is None:
                outcomes['fallback'] += 1
                continue
            side, _ = result
            pool = [Ray(tuple(row[j] for row in h), tuple(F(i == j) for i in range(n)))
                    for j in range(n) if j != target]
            goal = tuple(-row[target] for row in h)
            possible = not any(goal) or conic_witness(goal,pool,len(h)) is not None
            assert (side==1) == possible
            outcomes['checked'] += 1
            outcomes['feasible' if possible else 'infeasible'] += 1
    hard = [[F(i)**j for i in range(1,9)] for j in range(4)]
    try:
        target_witness(hard,8,7,'balanced',audit)
    except WideInterface:
        guard = True
    else:
        guard = False
    assert guard
    return {'planar_cones': len(planar), 'dense_original_certificates': records,
            'random_reference': outcomes, 'raw_tests': audit, 'wide_cut_guard': guard}


if __name__ == '__main__':
    print(json.dumps(checks(), sort_keys=True))
