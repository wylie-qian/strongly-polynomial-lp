"""Exact reduced-precision label boxes and terminal cofactor quotients."""

from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage15.block_intervals import dot, solve_square


def precision(n):
    p = (4_000_000 * n**3 - 1).bit_length()
    eta = F(1, 1 << p)
    return F(1, 1000 * n), eta, eta / 256


def check_quotients():
    checks = 0
    for n in (1, 2, 19, 10**50 + 7):
        eps, eta, e = precision(n)
        delta = 2 * n * eta
        assert delta <= eps**2 / 2
        assert 5 * n * delta + 2 * n * eps < F(1, 256)
        for a, b in product((F(0), F(1, 16), F(1, 2), F(1)), (F(1, 2), F(1))):
            for sa, sb, sx, sy, sign in product((-1, 1), repeat=5):
                true_a = sign * max(0, a + sa * 8 * e)
                true_b = b + sb * 8 * e
                short_a = sign * max(0, a + sx * e)
                short_b = b + sy * e
                assert true_b >= F(3, 8) and abs(true_a / true_b) <= 3
                assert abs(short_a / short_b - true_a / true_b) <= 144 * e <= eta
                checks += 1
    return checks


def paired_basis(n, r, block):
    """[I A] on positive slots, [-Aᵀ I] on negative slots."""
    positive = [[F(i == j) for j in range(r)] + list(map(F, block[i])) for i in range(r)]
    negative = [[-F(block[j][i]) for j in range(r)] +
                [F(i == j) for j in range(n - r)] for i in range(n - r)]
    return [tuple(row + [F(0)] * n) for row in positive] + [
        tuple([F(0)] * n + row) for row in negative]


def box_maxima(rows, lower, upper):
    """Enumerate vertices once, maximizing every slot in the bounded coefficient box."""
    n = len(rows)
    columns = list(zip(*rows))
    axes = [tuple(F(i == j) for i in range(n)) for j in range(n)]
    bounds = list(zip(axes, [F(1)] * n)) + list(zip(columns, [upper] * len(columns)))
    bounds += [(tuple(-v for v in column), bound) for column, bound in
               list(zip(axes, [F(1)] * n)) + list(zip(columns, [-lower] * len(columns)))]
    unique = list(dict.fromkeys(bounds))
    maxima = [None] * len(columns)
    for active in combinations(unique, n):
        c = solve_square([a for a, _ in active], [b for _, b in active])
        if c is None or any(dot(a, c) > bound for a, bound in unique):
            continue
        for i, column in enumerate(columns):
            value = dot(column, c)
            if maxima[i] is None or value > maxima[i]:
                maxima[i] = value
    assert all(x is not None for x in maxima)
    return maxima


def check_label_boxes():
    cases = [
        (1, 0, []), (1, 1, [[]]),
        (2, 1, [[F(-1, 3)]]), (2, 1, [[F(1, 3)]]),
        (2, 1, [[0]]), (2, 1, [[1]]), (2, 1, [[-1]]),
        (3, 1, [[0, 1]]), (3, 1, [[F(-1, 2), 1]]),
        (3, 2, [[1], [F(-1, 3)]]), (3, 2, [[1], [1]]),
    ]
    positive = negative = coordinates = 0
    for n, r, block in cases:
        eps, eta, _ = precision(n)
        rows = paired_basis(n, r, block)
        # Independent signed perturbations can also affect structural zeros.
        # This stresses the entrywise bound beyond the exact zero preservation in the procedure.
        approx = [tuple(x + (1 if (i + j) % 2 else -1) * eta
                        for j, x in enumerate(row)) for i, row in enumerate(rows)]
        true = box_maxima(rows, F(0), F(1))
        approximate = box_maxima(approx, -eps, F(2))
        for i in range(n):
            plus = approximate[i] >= F(1, 4)
            minus = approximate[i + n] >= F(1, 4)
            assert not (plus and minus)
            if true[i] >= F(1, 3):
                assert plus
                positive += 1
            if true[i + n] >= F(1, 3):
                assert minus and not plus
                negative += 1
            coordinates += 1
    return len(cases), coordinates, positive, negative


if __name__ == "__main__":
    print(f"{check_quotients()} exact signed cofactor quotients")
    cases, coords, positive, negative = check_label_boxes()
    print(f"{cases} paired LP boxes, {coords} coordinates, "
          f"{positive} visible positive and {negative} visible negative slots")
