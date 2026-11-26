"""Compare symbolic quotes to exhaustive prices and exercise a complete run."""

from itertools import product
from random import Random

from demand_search import DemandSearch


def small_prices():
    rng = Random(16)
    checked = 0
    for n, radius, trials in ((1, 2, 4), (2, 3, 30), (3, 2, 18), (4, 2, 3)):
        truth = tuple(rng.choice((-1, 1)) for _ in range(n))
        for index in range(trials):
            # Coordinate subspaces realize constant labels with these signs.
            history = [(tuple(rng.randrange(-radius, radius + 1) for _ in range(n)), truth)
                       for _ in range(index % 3)]
            targets = None if index % 2 == 0 else (index % n,)
            search = DemandSearch(n, radius, history, targets)
            if not search.active:
                continue
            active = [t for t, sign in search.signs.items() if sign == 0]
            t = active[0] if len(active) == 1 else 0
            bound = radius - 1 if len(active) == 1 else 2 * (n - 1) * (radius - 1)
            brute = min(search.objective((*p[:t], 0, *p[t:]))
                        for p in product(range(-bound, bound + 1), repeat=n - 1))
            assert search.objective(search.quote()) == brute
            checked += 1
    return checked


def complete_run():
    radius, n = 16, 3
    # A positive ray on coordinates 0,1 and negative singleton 2. Label every
    # positive slot within two units of the top. The other labels may be negative.
    demands, truth = (3, 12), {0: 1, 1: 1, 2: -1}
    history = []
    weights = []
    while True:
        search = DemandSearch(n, radius, history)
        weight = search.pairs
        if weights:
            assert 2 * weight <= weights[-1]
        weights.append(weight)
        if not weight:
            assert search.signs == truth
            return weights
        price = search.quote()
        scores = [demand - p for demand, p in zip(demands, price)]
        z = tuple(1 if score + 2 >= max(scores) else -1 for score in scores) + (-1,)
        history.append((price, z))


def wide_radius():
    n, radius, target = 3, 2**40, 0
    zeros = (0,) * n
    history = [(zeros, (1, -1, -1))]
    search = DemandSearch(n, radius, history, (target,))
    price = search.quote()
    assert price != zeros and search.objective(price) < search.objective(zeros)
    largest = 0
    for z in product((-1, 1), repeat=n):
        after = DemandSearch(n, radius, [*history, (price, z)], (target,))
        largest = max(largest, after.pairs)
    assert 4 * largest <= search.pairs
    return price, search.pairs, largest


if __name__ == "__main__":
    print("Symbolic quotes matching price enumeration:", small_prices(), flush=True)
    print("Complete three-coordinate run, successive pair counts:", complete_run(), flush=True)
    print("Three coordinates, R=2^40, quote and worst child over all eight replies:",
          wide_radius(), flush=True)
