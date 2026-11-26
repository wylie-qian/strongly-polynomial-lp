"""Independent integer checks of the demand-difference zone counter."""

from itertools import product
from math import comb, prod
from random import Random

if __package__:
    from .symbolic_pool import SymbolicPool, evaluate_pool
else:
    from symbolic_pool import SymbolicPool, evaluate_pool


def explicit_pool(radius, side, anchor, dimension, history):
    others = [i for i in range(dimension) if i != anchor]
    versions = []
    for values in product((None, *range(1 - radius, radius)), repeat=len(others)):
        demand = {anchor: 0}
        demand.update((i, a) for i, a in zip(others, values) if a is not None)
        for prices, labels in history:
            utilities = {i: a - side * prices[i] for i, a in demand.items()}
            maximum = max(utilities.values())
            if any(labels[i] != side and value == maximum for i, value in utilities.items()):
                break
        else:
            versions.append(demand)
    return versions


def explicit_value(versions, side, price):
    return sum(max(a - side * price[i] for i, a in demand.items()) for demand in versions)


def compare(radius, side, anchor, dimension, history, trials):
    versions = explicit_pool(radius, side, anchor, dimension, history)
    pool = SymbolicPool(radius, side, anchor, dimension, history)
    assert pool.count == len(versions), (radius, side, anchor, history)
    for price in trials:
        expected = len(versions), explicit_value(versions, side, price)
        assert pool.evaluate(price) == expected, (radius, side, anchor, history, price)
    return len(trials)


def sum_of_powers(endpoint, exponent):
    # Newton interpolation in the binomial basis, using just small integer sums.
    row = [sum(j ** exponent for j in range(1, k + 1)) for k in range(exponent + 2)]
    coefficients = []
    while row:
        coefficients.append(row[0])
        row = [y - x for x, y in zip(row, row[1:])]
    return sum(x * comb(endpoint, k) for k, x in enumerate(coefficients) if k <= endpoint)


def check_large():
    radius = 2 ** 1024 + 37
    bound = radius - 1
    checks = 0
    for dimension in range(1, 7):
        d = dimension - 1
        count = (2 * radius) ** d
        utility = (bound * count - sum_of_powers(2 * radius - 1, d)
                   + sum_of_powers(radius, d))
        for side in (-1, 1):
            # A common shift can make every utility negative, with the maxima unchanged.
            for shift in (0, radius + 5):
                result = evaluate_pool(radius, side, d, [], (shift,) * dimension)
                assert result == (count, utility - side * shift * count)
                checks += 1

    dimension, anchor = 5, 2
    bounds = {0: -bound // 2, 1: bound // 3, 3: -bound // 5, 4: bound - 7}
    for side in (1, -1):
        history = []
        for index, low in bounds.items():
            signed = [2 * radius] * dimension
            signed[anchor], signed[index] = 0, low - 1
            labels = [-side] * dimension
            labels[index] = side
            history.append((tuple(side * x for x in signed), tuple(labels)))
        count = prod(bound - low + 1 for low in bounds.values())
        pool = SymbolicPool(radius, side, anchor, dimension, history)
        for index, low in bounds.items():
            price = [0] * dimension
            price[index] = -4 * radius * side
            utility = count * (low + bound) // 2 + 4 * radius * count
            assert pool.evaluate(price) == (count, utility)
            checks += 1
    return checks


def verify():
    checks = 0
    signs = tuple(product((-1, 1), repeat=2))
    records = [((x, 0), labels) for x in range(-2, 3) for labels in signs]
    for history in product(records, repeat=2):
        for side in (-1, 1):
            checks += compare(2, side, 1, 2, history,
                              [(x, 1) for x in range(-2, 4)])
    rng = Random(62819037)
    for dimension in range(1, 6):
        for radius in (1, 2, 3):
            for run in range(12):
                target = rng.randrange(dimension)
                side = rng.choice((-1, 1))
                history = []
                for _ in range(run % 6):
                    prices = tuple(rng.randrange(-3, 4) for _ in range(dimension))
                    labels = tuple(rng.choice((-1, 1)) for _ in range(dimension))
                    history.append((prices, labels))
                trials = [(0,) * dimension]
                trials.extend(tuple(rng.randrange(-4, 5) for _ in range(dimension))
                              for _ in range(4))
                checks += compare(radius, side, target, dimension, history, trials)
    large = check_large()
    print(f"{checks} exact comparisons against explicit versions; "
          f"{large} closed-form checks at R=2**1024+37, dimensions 1 through 6")


if __name__ == "__main__":
    verify()
