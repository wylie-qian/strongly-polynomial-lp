"""Exact anchored or simultaneous pricing with symbolic demand pools."""

from functools import cache

from symbolic_pool import SymbolicPool


def integer_minimum(dimension, bound, value):
    """Minimize this market on p[0]=0, |p[i]| <= bound using finite differences.

    With any integer prefix fixed, the continuous minimum over remaining
    coordinates has an integer optimizer. Its profile in the next free
    coordinate is convex. Binary search therefore finds its leftmost minimum.
    """
    @cache
    def best(prefix):
        if len(prefix) == dimension:
            return value(prefix), prefix
        lo, hi = -bound, bound
        while lo < hi:
            mid = (lo + hi) // 2
            if best((*prefix, mid))[0] <= best((*prefix, mid + 1))[0]:
                hi = mid
            else:
                lo = mid + 1
        return best((*prefix, lo))

    return best((0,))


class DemandSearch:
    """Price for one or all requested coordinates of one calibration run."""

    def __init__(self, dimension, radius, history=(), targets=None):
        if dimension < 1 or radius < 1:
            raise ValueError("dimension and radius must be positive")
        self.dimension = dimension
        self.radius = radius
        targets = tuple(range(dimension)) if targets is None else tuple(targets)
        if len(set(targets)) != len(targets) or not targets:
            raise ValueError("supply distinct targets")
        self.pools = {
            t: (SymbolicPool(radius, 1, t, dimension, history),
                SymbolicPool(radius, -1, t, dimension, history))
            for t in targets
        }
        self.active = [(a, b) for a, b in self.pools.values() if a.count and b.count]

    @property
    def pairs(self):
        return sum(a.count * b.count for a, b in self.active)

    @property
    def signs(self):
        """Coordinate signs certified by an empty opposite pool; zero is unresolved."""
        result = {}
        for t, (a, b) in self.pools.items():
            if not (a.count or b.count):
                raise ValueError(f"neither side is compatible at coordinate {t}")
            result[t] = 0 if a.count and b.count else (1 if a.count else -1)
        return result

    def objective(self, price):
        return sum(b.count * a.evaluate(price)[1] + a.count * b.evaluate(price)[1]
                   for a, b in self.active)

    def quote(self):
        if not self.active:
            raise ValueError("all target signs are already determined")
        # For a single anchor one can fix its own price to zero and clip every
        # other coordinate to radius-1. Reorder coordinates only for the search.
        active_targets = [t for t, (a, b) in self.pools.items() if a.count and b.count]
        if len(active_targets) == 1:
            anchor = active_targets[0]
            order = [anchor, *(j for j in range(self.dimension) if j != anchor)]
            inverse = [order.index(j) for j in range(self.dimension)]

            def restore(point):
                return tuple(point[j] for j in inverse)

            _, point = integer_minimum(self.dimension, self.radius - 1,
                                       lambda p: self.objective(restore(p)))
            return restore(point)
        bound = 2 * (self.dimension - 1) * (self.radius - 1)
        return integer_minimum(self.dimension, bound, self.objective)[1]
