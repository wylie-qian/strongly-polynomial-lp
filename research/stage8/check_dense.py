"""Verify both LP certificates and the objective gap using exact rationals."""
from fractions import Fraction as F


def apply(matrix, vector):
    return [sum(a * b for a, b in zip(row, vector)) for row in matrix]


def main():
    cases = 0
    for n in range(1, 11):
        h = [[F(i == j) - F(1, 2 * n) for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(n):
                matrix = [[F(k == l) + F(1, n) + F((k, l) == (i, j), 2)
                           for l in range(n)] for k in range(n)]
                den = 1 + h[j][i] / 2
                x = [1 - h[k][i] / (2 * den) for k in range(n)]
                y = [1 - h[j][k] / (2 * den) for k in range(n)]
                assert all(0 < t < 2 for t in x) and min(y) > 0
                assert apply(matrix, x) == apply(zip(*matrix), y) == [2] * n
                assert 2 * sum(x) == 2 * n - 1 / (2 * den)
                assert 2 * n - 2 * sum(x) >= F(1, 3)
                cases += 1
    print(f"{cases} exact primal/dual certificates and value gaps passed.")


if __name__ == "__main__":
    main()
