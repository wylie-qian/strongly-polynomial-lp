"""Exact regression checks for lifting integer graph bases to square bases."""

from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "stage17"))
from check_compress import determinant, dot, lll, minus, nearest, orthogonal


def check_graph(scale, weights):
    d = len(weights)
    bound = 1 + scale + sum(map(abs, weights))
    padding = 4 ** (d + 1) * bound**2
    columns = [(padding,) + (0,) * d]
    for j, weight in enumerate(weights):
        tail = tuple(scale * int(i == j) for i in range(d))
        columns.append((weight,) + tail)
        assert -padding <= 2 * weight < padding
        assert dot(columns[-1], columns[-1]) < bound**2

    # The small-input reducer exercises the embedding, not the NSV time bound.
    reduced, stars = lll(columns)
    assert abs(determinant([list(col) for col in reduced])) == padding * scale**d
    normal = (scale,) + tuple(-weight for weight in weights)
    assert abs(dot(normal, reduced[-1])) == scale * padding
    coefficients = []
    for index, col in enumerate(reduced[:-1]):
        assert dot(normal, col) == 0
        assert all(x % scale == 0 for x in col[1:])
        coeffs = [x // scale for x in col[1:]]
        assert col[0] == dot(weights, coeffs)
        assert dot(col, col) * dot(normal, normal) < (scale * padding) ** 2
        if index:
            assert 2 * dot(stars[index], stars[index]) >= dot(stars[index-1], stars[index-1])
        coefficients.append(coeffs)
    assert abs(determinant(coefficients)) == 1


def check_size_reduction():
    # The relaxed size condition permits 5 and 9000 in the first GS direction.
    cols = [(1, 0, 0), (5, 1000, 0), (9000, 30, 2_000_000)]
    heights = (1, 1000, 2_000_000)
    for j, col in enumerate(cols):
        for i in range(j):
            assert 100 * abs(col[i]) <= 51 * heights[i] + heights[j]
    original_stars, mu = orthogonal(cols)
    assert any(abs(value) > 1 for row in mu for value in row)
    for j, col in enumerate(cols):
        for i in reversed(range(j)):
            step = nearest(mu[j][i])
            col = minus(col, cols[i], step)
            mu[j][i] -= step
            for k in range(i):
                mu[j][k] -= step * mu[i][k]
        cols[j] = col
    stars, actual = orthogonal(cols)
    assert stars == original_stars and actual == mu
    assert all(2 * abs(value) <= 1 for row in actual for value in row)


def checks():
    instances = [(scale, w) for d in (1, 2, 3) for w in product((-1, 0, 1), repeat=d)
                 for scale in (1, 3, 8)]
    rng = Random(2204)
    for d in (2, 3, 4):
        for _ in range(4):
            instances.append((rng.randrange(1, 13), tuple(rng.randint(-300, 300) for _ in range(d))))
    instances += [(7, (2**61, -2**61 + 1)), (5, (2**30, 0, -(2**52)))]
    for scale, weights in instances:
        check_graph(scale, weights)
    check_size_reduction()

    delta, eta, theta = Fraction(9, 10), Fraction(51, 100), Fraction(1, 100)
    a = Fraction(4, 3)
    assert (delta - eta**2) * a**2 - 2 * eta * theta * a - (1 + theta**2) > 0
    assert a**2 < 2
    eps = Fraction(1, 8)
    lattice = max(2 * (5 + eps) + 6, 2 * (4 + eps) + 6 * (1 + eps))
    rebuild = max(18, lattice + 4)
    assert (lattice, rebuild, rebuild + 2) == tuple(Fraction(i, 4) for i in (65, 81, 89))
    print(f"{len(instances)} square graph completions recover a unimodular graph prefix")
    print(f"exact size reduction preserves Gram-Schmidt vectors; exponents {lattice}, {rebuild}, {rebuild+2}")


if __name__ == "__main__":
    checks()
