"""Rational certificates for mixed-arity independent price blocks.

No LP solver or numerical optimizer is needed. The certificates check local
charge inequalities, range-index exponents, total oracle calls and weighted
leaf depth. The pricing routines themselves are described in the research notes.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache


@lru_cache(None)
def unit_interval_log(t):
    """Enclose ln(t), 1 <= t <= 2, by 20 terms of the atanh series."""
    assert 1 <= t <= 2
    z = (t - 1) / (t + 1)
    lower = 2 * sum((z ** (2*i + 1) / (2*i + 1) for i in range(20)), F(0))
    return lower, lower + 2*z**41 / (41*(1-z*z))


@lru_cache(None)
def log_bounds(t):
    t = F(t)
    assert t > 0
    if t < 1:
        lower, upper = log_bounds(1/t)
        return -upper, -lower
    exponent = t.numerator.bit_length() - t.denominator.bit_length()
    if t < 2**exponent:
        exponent -= 1
    l, u = unit_interval_log(t / 2**exponent)
    l2, u2 = unit_interval_log(F(2))
    return exponent*l2 + l, exponent*u2 + u


@dataclass(frozen=True)
class Parameters:
    delta: F
    root_boost: F
    eta: F
    r: int
    c: F
    reserve: F
    rho: F
    transfer: F
    epsilon: F
    sigma: F
    root: int
    a_upper: F


PARAMS = {
    3: Parameters(F(22821,100000), F(90177,50000), F(4309,65536), 15133,
                  F(70949,1073741824), F(266,625), F(2087,10000), F(102083,1000),
                  F(3137693,10**9), F(4813123,10**10), 3198, F("55.021")),
    4: Parameters(F(47,260), F(501,250), F(35,512), 22037,
                  F(3,65536), F(81163,100000), F(38132,100000), F(311),
                  F(4446078,10**9), F(1062038,10**9), 2200, F("38.465")),
    5: Parameters(F(3737,25000), F(42173,20000), F(3915,65536), 51097,
                  F(42027,2147483648), F(6333,5000), F(1389,2500), F(574773,500),
                  F(4783837,10**9), F(233491,156250000), 2580, F("32.802")),
}


def certify_parameters(k, p):
    for t in (p.eta, p.c):
        assert 0 < t < 1 and t.denominator & (t.denominator - 1) == 0
    assert 0 < p.delta < F(1,2) and 1 < p.root_boost
    assert 0 < p.reserve and 0 < p.rho < 1
    assert p.r % 2 == 1 and p.root % 2 == 0
    assert 0 < p.epsilon and 0 < p.sigma
    normalizer = 1 + (p.root_boost**2 - 1)*p.delta
    phi = p.root_boost / normalizer
    density = p.root_boost**2 / normalizer
    mass = 1 + p.reserve / (1-p.rho)
    hit = 1 - (1-p.delta)**k
    assert max(density**k, density**k/(p.delta*p.reserve), density**(k+1)/p.rho) < p.transfer
    good_lo = log_bounds(1 + p.eta)[0]
    bad_lo = log_bounds(1 - p.eta)[0]
    assert p.epsilon < hit*good_lo + (1-hit)*bad_lo
    assert p.epsilon < p.sigma*p.r/p.transfer + bad_lo
    reinvest_lo = log_bounds(1 - p.c)[0]
    offset_hi = log_bounds((1+p.eta)/p.c)[1]
    fee = F(1, 2**60)
    assert p.eta < F(1, 8)
    assert p.sigma + mass*fee < p.epsilon/2 + mass*reinvest_lo - mass*offset_hi/p.r
    assert mass < p.sigma*p.root
    assert 2*p.c <= 1+p.eta
    assert 1 < phi and log_bounds(p.r)[1] < p.a_upper*log_bounds(phi)[0]
    return phi


# Each pair is (number of slots, quota in hundredths of an exponent).
# Different machine models can use different feasible schedules.
RANGE_FAST = ((5,1433),(5,1146),(5,918),(4,943),(4,707),(3,740),(3,494))
BATCH_FAST = ((5,1441),(5,1152),(5,922),(4,941),(4,706),(3,725),(3,483))
SUMMARY_FAST = ((5,1435),(5,1148),(4,1173),(4,879),(3,913),(3,609))

# Columns after the model name and calibration exponent are the register and
# short-bit schedules, followed by their upward-rounded certified exponents.
CASES = (
    ("range", 13, RANGE_FAST, RANGE_FAST, "84.69", "88.69"),
    ("range", 17, RANGE_FAST, RANGE_FAST, "84.69", "88.69"),
    ("range", 23, ((5,1445),(5,1156),(4,1181),(4,885),(4,664),(3,694)),
     SUMMARY_FAST, "85.25", "88.75"),
    ("batch", 13, BATCH_FAST, BATCH_FAST, "81.05", "85.05"),
    ("batch", 17, ((5,1442),(5,1154),(4,1173),(4,880),(3,899),(3,599)),
     BATCH_FAST, "81.14", "85.05"),
    ("batch", 23, ((5,1478),(5,1182),(4,1201),(4,901),(3,920)),
     ((5,1450),(5,1160),(4,1179),(4,884),(4,664),(3,683)), "82.90", "85.54"),
    ("summary", 13, SUMMARY_FAST, SUMMARY_FAST, "79.75", "83.75"),
    ("summary", 17, ((5,1441),(5,1153),(5,922),(4,947),(3,981),(3,654)),
     SUMMARY_FAST, "80.06", "83.75"),
    ("summary", 23, ((5,1476),(5,1181),(4,1206),(4,904),(3,914)),
     ((5,1449),(5,1159),(5,928),(4,953),(4,714),(3,745)), "81.81", "84.48"),
)


def schedule_cost(mode, cal, quotas):
    leaf_gain = sum((F(q,100)-4)/PARAMS[k].a_upper for k, q in quotas)
    assert leaf_gain > 1
    prefix = F(0)
    market, flow, small_query = F(0), F(0), F(0)
    for k, q in quotas:
        x = F(q,100)
        assert x > 4
        cut_overhead = {"range": 5, "batch": F(5,k), "summary": 0}[mode]
        market = max(market, k+3+cut_overhead+prefix+k*x)
        prefix += x
        # Conservative Edmonds-Karp accounting, applied per block type.
        flow = max(flow, 3*k+7+prefix)
        # Read-only batched cuts and representative-market scans have this term.
        small_query = max(small_query, k+8+prefix)
    oracle = 2+cal+prefix
    aux = 7 + prefix  # Coordinate medians, price serialization, ancestor stack.
    regular = max(market, flow, small_query, aux, oracle, 28)
    short_bits = max(market+4, flow+4, small_query+4, aux, oracle, 28)
    return regular, short_bits, leaf_gain, prefix


def ceil_display(x):
    hundredths = -((-100*x.numerator)//x.denominator)
    return f"{hundredths//100}.{hundredths%100:02d}"


if __name__ == "__main__":
    for k,p in PARAMS.items():
        certify_parameters(k,p)
        print(f"{k} slots: a < {p.a_upper}, local transfers and payments passed")
    for mode, cal, regular, short, regular_claim, short_claim in CASES:
        regular_cost, _, gain_r, prefix_r = schedule_cost(mode, cal, regular)
        _, short_cost, gain_s, prefix_s = schedule_cost(mode, cal, short)
        assert ceil_display(regular_cost) == regular_claim
        assert ceil_display(short_cost) == short_claim
        print(mode, "calibration", cal, "register", regular_claim, "short", short_claim,
              "leaf gains > 1:", min(gain_r, gain_s) > 1,
              "proposal exponents", prefix_r, prefix_s)
