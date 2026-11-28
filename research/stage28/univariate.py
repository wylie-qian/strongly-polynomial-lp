"""Exact small-case checks of univariate LP certificates, including an algebraic root."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from functools import total_ordering
from itertools import combinations
import json
from math import factorial


def dot(left, right):
    return sum(a * b for a, b in zip(left, right, strict=True))


def sign(value):
    return (value > 0) - (value < 0)


@total_ordering
@dataclass(frozen=True, eq=False)
class Golden:
    a: F
    b: F = F(0)

    @staticmethod
    def convert(value):
        return value if isinstance(value, Golden) else Golden(F(value))

    def __add__(self, other):
        other = self.convert(other)
        return Golden(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __neg__(self):
        return Golden(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-self.convert(other))

    def __rsub__(self, other):
        return self.convert(other) + (-self)

    def __mul__(self, other):
        other = self.convert(other)
        return Golden(
            self.a * other.a + self.b * other.b,
            self.a * other.b + self.b * other.a + self.b * other.b,
        )

    __rmul__ = __mul__

    def inverse(self):
        conjugate = Golden(self.a + self.b, -self.b)
        norm = (self * conjugate).a
        return Golden(conjugate.a / norm, conjugate.b / norm)

    def __truediv__(self, other):
        return self * self.convert(other).inverse()

    def __rtruediv__(self, other):
        return self.convert(other) * self.inverse()

    def __pow__(self, exponent):
        base = self if exponent >= 0 else self.inverse()
        exponent = abs(exponent)
        result = Golden(F(1))
        while exponent:
            if exponent & 1:
                result *= base
            base *= base
            exponent >>= 1
        return result

    def __eq__(self, other):
        other = self.convert(other)
        return self.a == other.a and self.b == other.b

    def __lt__(self, other):
        difference = self - other
        a, b = 2 * difference.a + difference.b, difference.b
        if a * b >= 0:
            return a < 0 or b < 0
        return (a < 0) if a * a > 5 * b * b else (b < 0)

    def __abs__(self):
        return -self if self < 0 else self

    def __bool__(self):
        return bool(self.a or self.b)


def recognize(entries, bound):
    """Return a power anchor and all exponents, without extracting a root."""
    entries = tuple(x if isinstance(x, Golden) else F(x) for x in entries)
    anchor = next((abs(x) for x in entries if abs(x) not in (0, 1)), None)
    if anchor is None:
        return F(1), 1, tuple(0 for _ in entries)
    if anchor < 1:
        anchor = 1 / anchor
    for power in range(1, bound + 1):
        exponents = []
        for entry in entries:
            if not entry:
                exponents.append(0)
                continue
            target = abs(entry)**power
            low, high = -bound, bound
            while low < high:
                mid = (low + high) // 2
                if anchor**mid < target:
                    low = mid + 1
                else:
                    high = mid
            if anchor**low != target:
                break
            exponents.append(low)
        if len(exponents) == len(entries):
            return anchor, power, tuple(exponents)
    return None


def empty(width):
    return (0,) * width


def unit(index, width):
    return tuple(int(j == index) for j in range(width))


def neg(row):
    return tuple(-x for x in row)


def assemble(width, *blocks):
    row = [0] * width
    for start, data in blocks:
        row[start:start + len(data)] = data
    return tuple(row)


def certificate_systems(a, b, c):
    m, n = len(b), len(c)
    columns = tuple(zip(*a))
    farkas = tuple(col + neg(col) + neg(unit(j, n)) for j, col in enumerate(columns))
    yield "infeasible", farkas + (b + neg(b) + empty(n),), empty(n) + (-1,)

    ray = tuple(row + empty(n) for row in a) + tuple(empty(n) + row for row in a)
    yield "unbounded", ray + (empty(n) + c,), b + empty(m) + (-1,)

    slack, scale = n + 2 * m, 2 * n + 2 * m
    surplus, excess = scale + 1, scale + n + 1
    width = excess + 1
    optimal = [assemble(width, (0, row), (scale, (-rhs,))) for row, rhs in zip(a, b, strict=True)]
    for j, col in enumerate(columns):
        optimal.append(assemble(width, (n, col), (n + m, neg(col)), (slack + j, (1,)), (scale, (-c[j],))))
    optimal.append(assemble(width, (0, c), (n, neg(b)), (n + m, b)))
    for j in range(n):
        optimal.append(assemble(width, (j, (1,)), (slack + j, (1,)), (surplus + j, (-1,))))
    optimal.append(assemble(width, (scale, (1,)), (excess, (-1,))))
    yield "optimal", tuple(optimal), empty(m + n + 1) + (1,) * (n + 1)


def phase_one(inequalities, rhs, width):
    """Tiny exact simplex with Bland's rule. Only used by the finite checks."""
    rows = len(rhs)
    negative = tuple(i for i, b in enumerate(rhs) if b < 0)
    artificial = {i: width + rows + j for j, i in enumerate(negative)}
    variables = width + rows + len(negative)
    cost = empty(width + rows) + (1,) * len(negative)
    basis, tableau = [], []
    for i, (row, b) in enumerate(zip(inequalities, rhs, strict=True)):
        if i in artificial:
            position = artificial[i]
            line = assemble(variables, (0, neg(row)), (width + i, (-1,)), (position, (1,)))
            basis.append(position)
        else:
            line = assemble(variables, (0, row), (width + i, (1,)))
            basis.append(width + i)
        tableau.append([F(coefficient) for coefficient in (*line, abs(b))])

    while True:
        entering = next((j for j in range(variables) if j not in basis and
                         cost[j] < sum(cost[k] * row[j] for k, row in zip(basis, tableau, strict=True))), None)
        if entering is None:
            if any(cost[j] and row[-1] > 0 for j, row in zip(basis, tableau, strict=True)):
                return None
            answer = [F(0)] * width
            for j, row in zip(basis, tableau, strict=True):
                if j < width:
                    answer[j] = row[-1]
            return tuple(answer)
        leaving = min((i for i, row in enumerate(tableau) if row[entering] > 0),
                      key=lambda i: (tableau[i][-1] / tableau[i][entering], basis[i]))
        pivot = tableau[leaving]
        pivot = [x / pivot[entering] for x in pivot]
        tableau[leaving] = pivot
        basis[leaving] = entering
        for i, row in enumerate(tableau):
            if i != leaving and row[entering]:
                factor = row[entering]
                tableau[i] = [x - factor * y for x, y in zip(row, pivot, strict=True)]


def reconstruct(matrix, rhs, support, pivot_rows=None):
    """Recover the exact original solution on the support chosen by the short LP."""
    width = len(matrix[0])
    convert = Golden.convert if any(isinstance(x, Golden) for row in matrix for x in row) else F
    work = [[*(convert(row[j]) for j in support), convert(b)] for row, b in zip(matrix, rhs, strict=True)]
    identities = list(range(len(rhs)))
    for j in range(len(support)):
        if pivot_rows is None:
            pivot = next((i for i in range(j, len(work)) if work[i][j]), None)
        else:
            pivot = identities.index(pivot_rows[j], j)
        if pivot is None or not work[pivot][j]:
            return None
        work[j], work[pivot] = work[pivot], work[j]
        identities[j], identities[pivot] = identities[pivot], identities[j]
        factor = work[j][j]
        work[j] = [x / factor for x in work[j]]
        for i, row in enumerate(work):
            if i != j and row[j]:
                work[i] = [x - row[j] * y for x, y in zip(row, work[j], strict=True)]
    solution = [0] * width
    for i, j in enumerate(support):
        solution[j] = work[i][-1]
    if any(x < 0 for x in solution) or any(dot(row, solution) != b for row, b in zip(matrix, rhs, strict=True)):
        return None
    return tuple(solution), tuple(identities[:len(support)])


def short_solution(matrix, rhs):
    width = len(matrix[0])
    return phase_one(matrix + tuple(map(neg, matrix)), rhs + neg(rhs), width)


def validate(a, b, c, status, solution):
    m, n = len(b), len(c)
    columns = tuple(zip(*a))
    if status == "infeasible":
        y = tuple(solution[i] - solution[m + i] for i in range(m))
        assert dot(b, y) == -1 and all(dot(col, y) >= 0 for col in columns)
        return (y,)
    x = solution[:n]
    if status == "unbounded":
        direction = solution[n:]
        assert min(x) >= 0 and min(direction) >= 0
        assert tuple(dot(row, x) for row in a) == b
        assert all(dot(row, direction) == 0 for row in a) and dot(c, direction) == -1
        return x, direction
    offset = n + 2 * m
    scale = solution[offset + n]
    assert scale >= 1
    x = tuple(z / scale for z in x)
    y = tuple((solution[n + i] - solution[n + m + i]) / scale for i in range(m))
    slack = tuple(z / scale for z in solution[offset:offset + n])
    assert tuple(dot(row, x) for row in a) == b and min(x) >= 0
    assert tuple(dot(col, y) + s for col, s in zip(columns, slack, strict=True)) == c
    assert min(slack) >= 0 and dot(c, x) == dot(b, y)
    assert all(u * v == 0 and u + v > 0 for u, v in zip(x, slack, strict=True))
    return x, y, slack


def floor_scaled(value, scale, size):
    low, high = -size * scale, size * scale + 1
    while high - low > 1:
        mid = (low + high) // 2
        if F(mid, scale) <= value:
            low = mid
        else:
            high = mid
    return low


def rounded_root_solution(matrix, rhs, bound, limit):
    """Use the bounded residual oracle and recover the minimum feasible support."""
    ceiling = 1 << (limit - 1).bit_length()
    scale = 64 * ceiling**2 * bound**2
    margin = F(1, 8 * ceiling * bound)
    short = tuple(tuple(F(floor_scaled(value, scale, 4), scale) for value in row) for row in matrix)
    short_rhs = tuple(F(floor_scaled(value, scale, 4), scale) for value in rhs)
    columns = tuple(range(len(matrix[0])))

    def feasible(support):
        trimmed = tuple(tuple(row[j] for j in support) for row in short)
        width = len(support)
        inequalities = trimmed + tuple(map(neg, trimmed)) + tuple(unit(j, width) for j in range(width))
        targets = tuple(g + margin for g in short_rhs + neg(short_rhs)) + (bound,) * width
        return phase_one(inequalities, targets, width) is not None

    if not feasible(columns):
        return None
    for j in columns:
        trimmed = tuple(i for i in columns if i != j)
        if feasible(trimmed):
            columns = trimmed
    result = reconstruct(matrix, rhs, columns)
    assert result is not None
    return result[0]


def result_at_short_parameter(short_lp, original_lp):
    for original, short in zip(certificate_systems(*original_lp), certificate_systems(*short_lp), strict=True):
        status, matrix, rhs = short
        point = short_solution(matrix, rhs)
        if point is not None:
            support = tuple(j for j, value in enumerate(point) if value > 0)
            picked = reconstruct(matrix, rhs, support)
            assert picked is not None
            recovered = reconstruct(original[1], original[2], support, picked[1])
            if recovered is None:
                return None
            return status, validate(*original_lp, status, recovered[0])
    raise AssertionError("No short certificate found")


def at_or_near_root(make_lp, parameter):
    """Exercise both endpoints and the exact-root guard on fixed-size fixtures."""
    scale = 1 << 24
    floor = floor_scaled(parameter, scale, 4)
    endpoints = F(floor - 1, scale), F(floor + 1, scale)
    assert endpoints[0] < parameter < endpoints[1]
    original = make_lp(parameter)
    for endpoint in endpoints:
        result = result_at_short_parameter(make_lp(endpoint), original)
        if result is not None:
            return *result, False

    # For these fixtures the known root is phi. Both embeddings have all
    # coefficient magnitudes at most four, and every coefficient is integral.
    # Thus each nonzero determinant has |det| >= 1/(K!4^K), by its integer norm.
    assert parameter == Golden(F(0), F(1))
    systems = tuple(certificate_systems(*original))
    limit = max(2 * len(matrix) + len(matrix[0]) + 2 for _, matrix, _ in systems)
    height = (factorial(limit) * 4**limit).bit_length()
    bound = 1 << (2 * height + 2)
    for status, matrix, rhs in systems:
        solution = rounded_root_solution(matrix, rhs, bound, limit)
        if solution is not None:
            return status, validate(*original, status, solution), True
    raise AssertionError("No exact-root certificate found")


def infeasible_only_at_root(t):
    base = ((1, 0, 1), (0, 1, 1), (t, 1, t**2))
    return tuple(row + neg(row) for row in base), (0, 0, 1), empty(6)


def unbounded_only_at_root(t):
    a, _, _ = infeasible_only_at_root(t)
    return a, empty(3), (0, 0, 1, 0, 0, -1)


def optimal_only_at_root(t):
    return ((1, 0, 1), (0, 1, 1), (t, 1, 0), (0, 0, 1)), (1, 1, t**2, 0), (t, 1, 0)


def determinant(matrix):
    work = [list(map(F, row)) for row in matrix]
    value = F(1)
    for j in range(len(work)):
        pivot = next((i for i in range(j, len(work)) if work[i][j]), None)
        if pivot is None:
            return F(0)
        if pivot != j:
            value = -value
            work[j], work[pivot] = work[pivot], work[j]
        factor = work[j][j]
        value *= factor
        for i in range(j + 1, len(work)):
            ratio = work[i][j] / factor
            work[i] = [x - ratio * y for x, y in zip(work[i], work[j], strict=True)]
    return value


def minor_signs(t):
    table = ((t, 1, t**-1, 0), (0, -1, t, 1), (1, 1, -t**2, t**-2))
    for k in range(1, 4):
        for rows in combinations(range(len(table)), k):
            for cols in combinations(range(len(table[0])), k):
                yield sign(determinant([[table[i][j] for j in cols] for i in rows]))


def run_checks():
    count = Counter()
    parameter = Golden(F(0), F(1))
    assert parameter**2 == parameter + 1
    assert parameter**-1 == parameter - 1
    reconstructed = recognize((F(8), F(-4), F(2), F(1, 2), 0), 6)
    assert reconstructed == (8, 3, (3, 2, 1, -1, 0))
    assert recognize((F(2), F(3)), 5) is None

    extreme = F(1 << 500)
    perturbation = F(1, 1 << 500)
    delta = F(1, 1 << 40)
    for original, short in ((extreme, F(64)), (1 / extreme, F(1, 64)),
                            (1 + perturbation, 1 + delta), (1 - perturbation, 1 - delta)):
        before, after = tuple(minor_signs(original)), tuple(minor_signs(short))
        assert before == after
        count["dominance or Taylor minor signs"] += len(before)

    lower, upper = 0, 1
    for _ in range(704):
        lower, upper = upper, lower + upper
    near_a, near_b = F(upper, lower), F(upper + lower, upper)
    assert min(near_a, near_b) < parameter < max(near_a, near_b)
    assert abs(near_a - near_b) < F(1, 1 << 900)
    fixtures = (
        (infeasible_only_at_root, "infeasible", "optimal"),
        (unbounded_only_at_root, "unbounded", "optimal"),
        (optimal_only_at_root, "optimal", "infeasible"),
    )
    for make_lp, exact_status, nearby_status in fixtures:
        status, answer, root_branch = at_or_near_root(make_lp, parameter)
        assert status == exact_status and answer and root_branch
        if status == "optimal":
            assert answer[0] == (1, 1, 0) and dot(make_lp(parameter)[2], answer[0]) == parameter + 1
        count[f"actual irrational-root {status} certificate"] += 1
        for nearby in (near_a, near_b):
            status, answer, root_branch = at_or_near_root(make_lp, nearby)
            assert status == nearby_status and answer and not root_branch
            count["arbitrary-height nearby rational certificates"] += 1
    return count


if __name__ == "__main__":
    print(json.dumps(run_checks(), indent=2, sort_keys=True))
