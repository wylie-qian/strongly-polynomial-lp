"""Build explicit LPs for the two-block one-sided label lower bound."""
from fractions import Fraction as F
from itertools import product


def orthogonal_rows(weights):
    """A basis of the hyperplane perpendicular to positive weights."""
    rows = []
    for j in range(1, len(weights)):
        row = [F(0)] * len(weights)
        row[0], row[j] = -weights[j], weights[0]
        rows.append(row)
    return rows


def as_lp(basis):
    """Use coordinate zero as the homogenizing scalar, and return A, b for Ax <= b."""
    lead = next(j for j, row in enumerate(basis) if row[0] != 0)
    anchor = [v / basis[lead][0] for v in basis[lead]]
    kernel = [
        [a - row[0] * h for a, h in zip(row[1:], anchor[1:])]
        for j, row in enumerate(basis) if j != lead
    ]
    a = [[-column[i] for column in kernel] for i in range(len(anchor) - 1)]
    return a, anchor[1:]


def make_pair(center, radius):
    """Return two LPs and the negative instance's normalized Farkas multiplier."""
    assert len(center) >= 2 and all(isinstance(p, int) and 1 <= p <= radius for p in center)
    n = len(center)
    u = [F(2 ** p) for p in center]
    w = [F(2 ** (radius + 1 - p)) for p in center]
    zero = [F(0)] * n
    hyperplane = orthogonal_rows(w)
    positive = [u + zero] + [zero + row for row in hyperplane]
    negative = [row + zero for row in hyperplane] + [zero + u]
    multipliers = [v / w[0] for v in w[1:]] + zero
    return as_lp(positive), as_lp(negative), multipliers


def main():
    cases = 0
    for n in (2, 3, 4):
        for center in product((16, 32, 48), repeat=n):
            (ap, bp), (am, bm), y = make_pair(center, 80)
            assert len(ap) == len(am) == 2 * n - 1
            assert all(len(row) == n - 1 for row in ap + am)
            assert min(bp) >= 0  # The origin is feasible.
            assert min(y) >= 0
            assert all(sum(a * v for a, v in zip(col, y)) == 0 for col in zip(*am))
            assert sum(b * v for b, v in zip(bm, y)) == -1
            cases += 1
    print(f"{cases} equal-size LP pairs: exact primal feasibility and normalized Farkas certificates passed.")


if __name__ == "__main__":
    main()
