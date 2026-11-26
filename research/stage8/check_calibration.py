"""Check the zero-price reduction using independent rational row elimination."""
from fractions import Fraction as F
from itertools import product
from random import Random


def identity(rows, multiplier=1):
    return [[F(multiplier) if i == j else F(0) for j in range(rows)] for i in range(rows)]


def matmul(left, right):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*right)] for row in left]


def scaled(matrix, divisor):
    return [[F(x, divisor) for x in row] for row in matrix]


def check_instance(x, y, binary):
    n = len(x)
    sx, sy = (8 * n, 8 * n) if binary else tuple(
        8 * n * (1 + max(abs(entry) for row in a for entry in row)) for a in (x, y)
    )
    u, v = scaled(x, sx), scaled(y, sy)
    eye, zero = identity(n), [F(0)] * n
    h = [eye[i] + zero + v[i] for i in range(n)] + [u[i] + eye[i] + zero for i in range(n)]
    d = F(1, 8)
    g = [row + extra for row, extra in zip(h, identity(2 * n, d))]
    kernel = [row + [-entry for entry in col] for row, col in zip(identity(3 * n, d), zip(*h))]
    assert all(value == 0 for row in matmul(g, list(zip(*kernel))) for value in row)

    basis = []
    for j, row in enumerate(g):
        reduced = row.copy()
        for k, old in enumerate(basis):
            factor = reduced[k]
            reduced = [x - factor * y for x, y in zip(reduced, old)]
        assert reduced[j] == 1
        assert all(abs(value) <= d for k, value in enumerate(reduced) if k != j)
        basis.append(reduced)
    decoded = [[-entry * sx * sy for entry in row[2 * n : 3 * n]] for row in basis[n:]]
    assert decoded == matmul(x, y)


def check_rounding_envelope(n):
    # Rational upper bounds for expansion/contraction by at most 2/Q in log2.
    q = 64 * n
    factor_bound = 1 + F(4, q)
    assert factor_bound ** (q // 2) >= 2
    precision = 20 + 2 * n.bit_length()
    e = F(1, 2 ** (precision + 6))
    s2 = (8 * n) ** 2
    for k in range(1, n + 1):
        low = k / factor_bound - s2 * e
        high = k * factor_bound + s2 * e
        assert k - F(1, 2) < low <= k <= high < k + F(1, 2)


def main():
    tiny = [[bits[:2], bits[2:]] for bits in product((0, 1), repeat=4)]
    for x, y in product(tiny, repeat=2):
        check_instance(x, y, binary=True)
    rng = Random(20261126)
    for n in range(1, 8):
        for _ in range(3):
            x, y = ([[F(rng.randrange(-8, 9), rng.randrange(1, 10)) for _ in range(n)]
                     for _ in range(n)] for _ in range(2))
            check_instance(x, y, binary=False)
    for n in range(1, 33):
        check_rounding_envelope(n)
    print("256 binary pairs, 21 signed rational pairs, 528 integer decoding intervals passed.")


if __name__ == "__main__":
    main()
