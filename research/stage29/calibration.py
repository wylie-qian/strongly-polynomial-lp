"""Exact reference checks for quotient decoding in the coefficient lattice."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from research.stage17.check_compress import lll, nearest, one, orthogonal, sign_round
from research.stage17.real_trace import Restart, pow2
from research.stage24.calibration import Certificate
from research.stage25.calibration import rectangular_product
from research.stage26.basis import ShadowChart, check_chart, exact_labels, scaled_basis
from research.stage27.decoder import ModularMotherChart, scaled_log


def dot(left, right):
    return sum(a*b for a, b in zip(left, right, strict=True))


def dyadic_exponent(value):
    value = F(value)
    u, v = value.numerator, value.denominator
    if u > 0 and not (u & (u-1) or v & (v-1)):
        return u.bit_length()-v.bit_length()
    return None


def floor_log_ratio(value, base, multiplier, cap):
    """Read one capped log quotient with exact power comparisons."""
    assert value > 0 and base > 1 and multiplier >= 1 and cap >= 0
    value_log, base_log = dyadic_exponent(value), dyadic_exponent(base)
    if value_log is not None and base_log is not None:
        # Keep the large dyadic examples small inside the reference interpreter.
        ratio = F(multiplier*value_log, base_log)
        return ratio // 1 if abs(ratio) <= cap else None
    value = value ** multiplier
    negative = value < 1
    magnitude = 1/value if negative else value
    powers = []
    bit, power = 1, base
    while bit <= cap and power <= magnitude:
        powers.append((bit, power))
        bit *= 2
        power *= power
    quotient = 0
    for bit, power in reversed(powers):
        if quotient+bit <= cap and magnitude >= power:
            quotient += bit
            magnitude /= power
    if quotient == cap and magnitude > 1:
        return None
    return -quotient-int(magnitude != 1) if negative else quotient


def exponent_form(sources, coefficients):
    """Multiplicative lift of an integer form on logarithms."""
    logs = tuple(dyadic_exponent(value) for value in sources)
    if all(a is not None for a in logs):
        return pow2(dot(logs, coefficients))
    return prod(value**a for value, a in zip(sources, coefficients, strict=True))


@dataclass(frozen=True)
class Layer:
    scale: F
    gain: int
    cap: int
    prefix: int
    rows: tuple
    stars: tuple
    mu: tuple
    tail_powers: tuple


def fixed_tail_batch(layer, targets, precision):
    """Batch the triangular rounding steps with a common dyadic precision."""
    count = len(layer.rows)-layer.prefix
    denominator = 1 << precision
    scale = 16*denominator
    directions = [[nearest(a*denominator) for a in row] for row in layer.stars[layer.prefix:]]
    target_fields = [[int(16*a) for a in coordinate] for coordinate in zip(*targets)]
    projected = rectangular_product(directions, target_fields)
    rounded = [[0]*len(targets) for _ in range(count)]
    accepted = [True]*len(targets)

    def complete(lo, hi):
        if hi-lo == 1:
            for j, a in enumerate(projected[lo]):
                n = (a+scale//2)//scale
                rounded[lo][j] = n
                accepted[j] &= 3*abs(a-scale*n) <= scale
            return
        mid = (lo+hi)//2
        complete(mid, hi)
        coupling = [[16*nearest(layer.mu[j+layer.prefix][i+layer.prefix]*denominator)
                     for j in range(mid, hi)] for i in range(lo, mid)]
        update = rectangular_product(coupling, rounded[mid:hi])
        for dest, adjustments in zip(projected[lo:mid], update, strict=True):
            for j, a in enumerate(adjustments):
                dest[j] -= a
        complete(lo, mid)

    complete(0, count)
    return [tuple(values) if ok else None for values, ok in zip(zip(*rounded), accepted, strict=True)]


class CoefficientQuotients:
    """Use a fixed chain of normalized graph lattices for one learned set."""

    def __init__(self, sources, q, max_layers=2):
        self.sources = tuple(map(F, sources))
        self.q = q
        self.size = m = len(self.sources)
        self.layers = []
        self.bound = 0
        inverse_bound = (1 << (2*m+4))*(m+1)**2
        basis = [one(i, m) for i in range(m)]
        cutoff = 4*(m+1)
        self.complete = False
        while basis:
            basis, _ = lll(basis)
            values = tuple(exponent_form(self.sources, row) for row in basis)
            scale = max(max(z, 1/z) for z in values)
            size_bound = max(sum(map(abs, row)) for row in basis)
            gain = 1 << (2*cutoff**len(basis)*size_bound-1).bit_length()
            log_scale = floor_log_ratio(scale, F(2), 1, 16*gain)
            if log_scale is not None:
                # Use an observed upper bound for the terminal logarithmic scale.
                if pow2(log_scale) < scale:
                    log_scale += 1
                self.residual_cap = q*(3+log_scale*inverse_bound*(1+self.bound))
                self.complete = True
                return
            if len(self.layers) == max_layers:
                return
            cap = 1 << (32*gain*inverse_bound*(1+self.bound)-1).bit_length()
            normal_digits = [floor_log_ratio(z, scale, cap, cap) for z in values]
            graph = [tuple(cap*a for a in row)+(gain*d,)
                     for row, d in zip(basis, normal_digits, strict=True)]
            lift, _ = lll(graph)
            rows = tuple(tuple(a//cap for a in row[:-1]) for row in lift)
            assert all(a % cap == 0 for row in lift for a in row[:-1])
            stars, mu = orthogonal([tuple(F(a, cap) for a in row) for row in lift])
            prefix = max((i+1 for i, star in enumerate(stars)
                          if dot(star, star) <= cutoff**2), default=0)
            if prefix == len(basis):
                return
            unit_stars = tuple(tuple(a/dot(star, star) for a in star) for star in stars)
            powers = tuple(exponent_form(self.sources, row) for row in rows[prefix:])
            self.layers.append(Layer(scale, gain, cap, prefix, rows, unit_stars, tuple(mu), powers))
            maximum_row = max(sum(map(abs, row)) for row in rows)
            bound_digit = (1 << (m+1))*(1+m*self.bound+cap)
            self.bound += m*maximum_row*bound_digit
            basis = list(rows[:prefix])
        self.residual_cap = 3*q
        self.complete = True

    def candidate(self, value):
        assert self.complete
        coefficients = [0]*self.size
        remainder = F(value)
        for layer in self.layers:
            t = floor_log_ratio(remainder, layer.scale, 16*layer.gain, layer.cap)
            if t is None:
                return None
            target = (*(-a for a in coefficients), F(t, 16))
            tail = []
            for i in range(len(layer.rows)-1, layer.prefix-1, -1):
                x = dot(target, layer.stars[i])-sum(layer.mu[j][i]*n for j, n in tail)
                n = nearest(x)
                if abs(x-n) > F(1, 3):
                    return None
                tail.append((i, n))
            for i, n in tail:
                coefficients = [c+n*b for c, b in zip(coefficients, layer.rows[i], strict=True)]
                remainder /= exponent_form((layer.tail_powers[i-layer.prefix],), (n,))
        assert max(map(abs, coefficients), default=0) <= self.bound
        assert value == remainder*exponent_form(self.sources, coefficients)
        d = floor_log_ratio(remainder, F(2), self.q, self.residual_cap)
        return None if d is None else Certificate(tuple(coefficients), F(d, self.q))


class QuotientMotherChart(ShadowChart):
    """Use the coefficient decoder at the real mother-minor interface in the dyadic test."""

    def __init__(self, rows, basis, max_layers=2):
        super().__init__(rows, basis)
        self.max_layers = max_layers
        self.rebuild()

    def rebuild(self):
        sources = tuple(abs(self.raw[key]) for key in self.learned)
        self.quotients = CoefficientQuotients(sources, self.q, self.max_layers)
        if not self.quotients.complete:
            for key in self.learned:
                if key not in self.proxies:
                    self.proxies[key] = scaled_log(abs(self.raw[key]), self.q)
            self.counters['rank_or_depth_fallbacks'] += 1
            ModularMotherChart.rebuild(self)
            return
        weights = [dyadic_exponent(x) for x in sources]
        budget = self.q*self.type_budget*(1+len(weights)*self.quotients.bound+self.quotients.residual_cap)
        rounded = sign_round((*weights, 1), budget)
        self.weights = tuple(F(x, rounded[-1]) for x in rounded[:-1])
        # The simulated prices use the exact, small signed integer anchors.
        assert self.weights == tuple(weights)
        self.decoded = dict(zip(self.learned, self.weights, strict=True))

    def batch(self, rows):
        if not self.quotients.complete:
            return ModularMotherChart.batch(self, rows)
        keys = dict.fromkeys([self.reference_key, *(key for row in rows for key, _ in row.values())])
        for key in keys:
            if key in self.decoded:
                continue
            value = abs(self.raw[key])
            target = dyadic_exponent(value)
            assert target is not None
            self.counters['mother_decodes'] += 1
            cert = self.quotients.candidate(value)
            if cert is None:
                assert all(abs(target-dot(c, self.weights)) > 2
                           for c in product((-1, 0, 1), repeat=len(self.learned)))
                self.learned.append(key)
                self.counters['restarts'] += 1
                self.rebuild()
                self.stored_triangle = None
                raise Restart
            proxy = dot(cert.coefficients, self.weights)+cert.residual
            assert proxy <= target < proxy+F(1, self.q)
            self.decoded[key] = proxy


def check_quotients():
    counters = Counter()
    for logs, layer_count in (((), 0), ((10000,), 1), ((10000, 20000), 1),
                              ((10000, 1000000), 2), ((0, -10000), 1)):
        decoder = CoefficientQuotients(tuple(pow2(a) for a in logs), 4)
        assert decoder.complete and len(decoder.layers) == layer_count
        ranks = [len(layer.rows) for layer in decoder.layers]
        assert all(a > b for a, b in zip(ranks, ranks[1:]))
        counters['graph_layers'] += layer_count
        targets = {dot(s, logs)+r for s in product((-1, 0, 1), repeat=len(logs))
                   for r in range(-2, 3)}
        for target in targets:
            cert = decoder.candidate(pow2(target))
            assert cert is not None and dot(cert.coefficients, logs)+cert.residual == target
            counters['signed_subset_targets'] += 1
    decoder = CoefficientQuotients((pow2(10000),), 4)
    assert decoder.candidate(pow2(5000)) is None
    assert decoder.candidate(pow2(-5000)) is None
    assert not CoefficientQuotients((pow2(10000), pow2(1000000)), 4, max_layers=1).complete
    counters['half_interval_rejections'] = 2
    counters['stage_limit_fallbacks'] = 1
    small = CoefficientQuotients((pow2(300),), 4)
    value = pow2(300)*F(3, 4)
    cert = small.candidate(value)
    assert cert is not None and cert.coefficients == (1,)
    numerator = int(4*cert.residual)
    assert pow2(numerator) <= F(3, 4)**4 < pow2(numerator+1)
    counters['non_dyadic_full_graph_targets'] = 1
    for value in (F(7, 5), F(5, 7), F(7, 4), F(4, 7)):
        for base in (F(2), F(3, 2)):
            d = floor_log_ratio(value, base, 16, 50)
            assert base**d <= value**16 < base**(d+1)
            counters['non_dyadic_quotient_checks'] += 1
    for value in (F(8), F(1, 8), F(9), F(1, 9), F(7), F(1, 7)):
        d = floor_log_ratio(value, F(2), 1, 3)
        assert (d is None) == (value not in (F(1, 8), F(8), F(7), F(1, 7)))
        if d is not None:
            assert pow2(d) <= value < pow2(d+1)
        counters['signed_cap_endpoints'] += 1
    return dict(counters)


def check_batch():
    logs = (100000, 163210, 177090)
    source = CoefficientQuotients(tuple(pow2(a) for a in logs), 4, max_layers=3)
    assert source.complete and any(len(layer.rows)-layer.prefix > 1 for layer in source.layers)
    inputs = [tuple(s) for s in product((-1, 0, 1), repeat=len(logs))]
    representatives = [[0]*len(logs) for _ in inputs]
    targets = [dot(s, logs) for s in inputs]
    checks = 0
    for layer in source.layers:
        scale = dyadic_exponent(layer.scale)
        batch = [(*(-a for a in c), F((F(16*layer.gain*(t-dot(c, logs)), scale))//1, 16))
                 for c, t in zip(representatives, targets, strict=True)]
        recovered = fixed_tail_batch(layer, batch, 2*layer.cap.bit_length()+20)
        for c, x, tail in zip(representatives, batch, recovered, strict=True):
            assert tail is not None
            for i, n in enumerate(tail, start=layer.prefix):
                real = dot(x, layer.stars[i])-sum(layer.mu[j][i]*tail[j-layer.prefix]
                                                 for j in range(i+1, len(layer.rows)))
                assert nearest(real) == n and abs(real-n) < F(1, 4)
                for j, value in enumerate(layer.rows[i]):
                    c[j] += n*value
                checks += 1
    for c, t in zip(representatives, targets, strict=True):
        cert = source.candidate(pow2(t))
        assert cert is not None and cert.coefficients == tuple(c)
    return {'batch_targets': len(inputs), 'tail_coordinates': checks}


def check_market():
    counters = Counter()
    e = 20000
    for sign in (-1, 1):
        rhs = tuple(sign*pow2(a) for a in (-e, -3*e//2, -5*e//2))
        chart = QuotientMotherChart(((*rhs, F(1)),), (3,))
        for price in ((0, 0, 0, 0), (-e, -3*e//2, -5*e//2, 0),
                      (-e-2, -3*e//2+1, -5*e//2, 0), (3, -3*e//2, -5*e//2-2, 0)):
            while True:
                try:
                    reply = chart.reply(price)
                except Restart:
                    counters['cold_restarts'] += 1
                else:
                    break
            scales = [pow2(-p) for p in price]
            check_chart(chart, reply, scales)
            exact = scaled_basis(chart.rows, scales, reply[2])
            labels = exact_labels(reply[0], reply[2], chart.eps)
            assert labels == exact_labels(exact, reply[2], chart.eps)
            counters['original_matrix_quotes'] += 1
            if price == (-e, -3*e//2, -5*e//2, 0):
                assert labels[3] == sign
                if sign > 0:
                    assert all(0 <= b for b in rhs)
                else:
                    assert rhs[0] < 0  # Farkas multiplier (1,0,0).
                counters['original_lp_certificates'] += 1
        counters['distinct_mother_decodes'] += chart.counters['mother_decodes']
    assert counters['cold_restarts'] == 4
    # Enter the same short-modulus fallback used at a stalled last direction.
    # A zero test cap forces it with a small, explicitly stored rational input.
    probe = QuotientMotherChart(((pow2(-1000), F(1)),), (1,), max_layers=0)
    price = (0, 0)
    while True:
        try:
            reply = probe.reply(price)
        except Restart:
            continue
        break
    check_chart(probe, reply, (F(1), F(1)))
    assert not probe.quotients.complete and probe.counters['rank_or_depth_fallbacks'] > 0
    counters['actual_fallback_quotes'] = 1
    return dict(counters)


if __name__ == '__main__':
    print(json.dumps({'quotients': check_quotients(), 'batch': check_batch(),
                      'market': check_market()}, sort_keys=True))
