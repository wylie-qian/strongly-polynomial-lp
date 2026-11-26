"""Audit a scalar-register geometry path and its explicit output conversion.

This is an operation-model prototype, not a Python running-time benchmark or
an implementation of the whole LP solver.  Python integers implement opaque
exact registers below.  The register interface deliberately exposes no floor,
bit length, indexing, or integer coercion to geometry/control code.
"""

from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
import json


@dataclass
class Cost:
    scalar: int = 0
    compared: int = 0
    emitted_bits: int = 0


class Register:
    def __init__(self, value, cost):
        self._value, self.cost = value, cost

    def __add__(self, other):
        self.cost.scalar += 1
        return Register(self._value + other._value, self.cost)

    def __sub__(self, other):
        self.cost.scalar += 1
        return Register(self._value - other._value, self.cost)

    def __mul__(self, other):
        self.cost.scalar += 1
        return Register(self._value * other._value, self.cost)

    def __lt__(self, other):
        self.cost.compared += 1
        return self._value < other._value

    def __le__(self, other):
        self.cost.compared += 1
        return self._value <= other._value

    def __int__(self):
        raise TypeError("opaque scalar registers must be converted by comparisons")


def tighten(dbm, i, j, bound):
    """Insert x_i-x_j <= bound into an already closed integral DBM."""
    if dbm[i][j] <= bound:
        return dbm
    zero = Register(0, bound.cost)
    if dbm[j][i] + bound < zero:
        return None
    return tuple(tuple(min(old, row[i] + bound + path)
                       for old, path in zip(row, dbm[j])) for row in dbm)


def scalar_moments_of_rectangle(lows, highs):
    """Integer count and twice each first moment, using no division or floor."""
    cost = lows[0].cost
    one = Register(1, cost)
    widths = [high - low + one for low, high in zip(lows, highs)]
    count = one
    for width in widths:
        count = count * width
    # 2 sum x_j = count * (low_j+high_j).  This remains integral even though
    # a consumer may represent the first moment as this numerator / 2.
    moments2 = tuple(count * (low + high) for low, high in zip(lows, highs))
    return count, moments2


def export_integer(value, bits):
    """Export |value| < 2^bits by comparisons; all emitted bits are charged."""
    cost = value.cost
    zero, one, two = (Register(v, cost) for v in (0, 1, 2))
    negative = value < zero
    remainder = zero - value if negative else value
    powers = [one]
    for _ in range(bits):
        powers.append(powers[-1] * two)
    if not remainder < powers[bits]:
        raise ValueError("the proved magnitude bound was violated")
    word = []
    for power in reversed(powers[:-1]):
        if power <= remainder:
            word.append("1")
            remainder = remainder - power
        else:
            word.append("0")
        cost.emitted_bits += 1
    cost.emitted_bits += 1
    return ("-" if negative else "+") + "".join(word)


def run_geometry(bits):
    cost = Cost()
    # Scaling all geometric data preserves every comparison branch.
    scale = 1 << bits
    base = ((0, 8, 9, 10), (8, 0, 17, 18), (9, 17, 0, 19), (10, 18, 19, 0))
    dbm = tuple(tuple(Register(v * scale, cost) for v in row) for row in base)
    for i, j, bound in ((1, 0, 4), (2, 1, 3), (3, 2, 2), (0, 3, -1)):
        dbm = tighten(dbm, i, j, Register(bound * scale, cost))
        assert dbm is not None
    lows = [Register(-v * scale, cost) for v in (1, 2, 3, 4)]
    highs = [Register(v * scale, cost) for v in (4, 3, 2, 1)]
    count, moments2 = scalar_moments_of_rectangle(lows, highs)
    # These are independent checks outside the scalar-register algorithm.
    expected = (5 * scale + 1) ** 4
    assert count._value == expected
    assert tuple(x._value for x in moments2) == tuple(expected * v * scale for v in (3, 1, -1, -3))
    geometry_cost = dict(vars(cost))
    assert cost.emitted_bits == 0
    sample = dbm[2][0] - Register(10 * scale, cost)
    raw = sample._value
    word = export_integer(sample, bits + 6)
    parsed = int(word[1:], 2) * (-1 if word[0] == "-" else 1)
    assert parsed == raw
    return {"data_scale_bits": bits, "geometry": geometry_cost,
            "with_one_boundary_export": dict(vars(cost)), "output_bits": len(word)}


def discrepancy_without_new_log_scale():
    out = []
    for length in (40, 120, 1024):
        delta = -Fraction(1, 1 << length)
        half = Fraction(1, 2)
        original = ((1, 0, half, -half), (0, 1, -half, half + delta))
        short = ((1, 0, half, -half), (0, 1, -half, half))
        # The short witness is row_0 + row_1; the corresponding original
        # cocircuit fails nonnegativity in its fourth coordinate.
        short_witness = tuple(a + b for a, b in zip(*short))
        true_witness = tuple(a + b for a, b in zip(*original))
        assert all(x >= 0 for x in short_witness) and true_witness[-1] < 0
        minor = original[0][2] * original[1][3] - original[0][3] * original[1][2]
        assert minor == half * delta
        # Suppose another already scanned ray has coefficient 2^-length.
        # The new magnitude log is known_log - 1, with coefficient norm one.
        known_log = -length
        reported_minor_log = known_log - 1
        assert abs(minor) == Fraction(1, 1 << (-reported_minor_log))
        out.append({"known_dyadic_log": known_log,
                    "reported_wrong_minor_log": reported_minor_log,
                    "short_relation": "new_log = known_log - 1",
                    "new_sign_information": True,
                    "new_independent_magnitude_scale_implied": False})
    return out


if __name__ == "__main__":
    geometry = [run_geometry(bits) for bits in (8, 128, 1024)]
    assert all(item["geometry"] == geometry[0]["geometry"] for item in geometry)
    result = {"scalar_geometry": geometry,
              "wrong_minor_does_not_imply_new_scale": discrepancy_without_new_log_scale(),
              "scope": "Operation-interface and exact algebra checks, not a full dynamic-index or LP execution."}
    Path(__file__).with_suffix(".json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
