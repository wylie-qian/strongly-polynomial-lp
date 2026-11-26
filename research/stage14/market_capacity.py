"""Recover a scaled market neighborhood cut using bounded-arity value queries.

The callback G evaluates the one-sided market on independent signed-slot
prices. Capacities are for G(w) + G(-swap(w)); wealths may be exact rationals.
"""
from itertools import combinations


def subsets(items, max_size):
    for size in range(min(max_size, len(items)) + 1):
        yield from combinations(items, size)


def invert_small_subsets(coordinates, width, subset_total):
    weights = {}
    for subset in subsets(coordinates, width):
        if subset:
            value = subset_total(subset) - sum(
                weights.get(part, 0) for part in subsets(subset, len(subset) - 1)
            )
            if value < 0:
                raise ValueError("value oracle does not have the promised market structure")
            if value:
                weights[subset] = value
    return weights


def change(point, subset, step):
    result = list(point)
    for i in subset:
        result[i] += step
    return tuple(result)


def neighborhood_capacities(value, point, step, width, swap):
    """Return loss (all selected) and gain (any selected) hyperedge weights.

    swap must be the involution pairing the two signed slots. A negative
    step exchanges the increasing and decreasing copies of the lifted market.
    """
    coordinates = tuple(range(len(point)))
    if width < 0 or step == 0 or sorted(swap) != list(coordinates):
        raise ValueError("expected a nonzero step, nonnegative width and coordinate permutation")
    if any(swap[swap[i]] != i for i in coordinates):
        raise ValueError("expected an involution")
    reflected = tuple(-point[j] for j in swap)
    magnitude = abs(step)
    if step > 0:
        loss_point, gain_point = point, reflected
        loss_order, gain_order = coordinates, swap
    else:
        loss_point, gain_point = reflected, point
        loss_order, gain_order = swap, coordinates
    gain_full = change(gain_point, coordinates, -magnitude)
    loss_base, gain_max = value(loss_point), value(gain_full)

    def all_selected(subset):
        selected = (loss_order[i] for i in subset)
        return loss_base - value(change(loss_point, selected, magnitude))

    def all_omitted(subset):
        omitted = (gain_order[i] for i in subset)
        return gain_max - value(change(gain_full, omitted, magnitude))

    return (invert_small_subsets(coordinates, width, all_selected),
            invert_small_subsets(coordinates, width, all_omitted))


def delta_from_capacities(loss, gain, selected):
    return (sum(weight for edge, weight in gain.items() if not selected.isdisjoint(edge))
            - sum(weight for edge, weight in loss.items() if selected.issuperset(edge)))


def verify():
    from fractions import Fraction
    import random

    rng = random.Random(20261127)
    checked = 0
    for dimension in (2, 4, 6):
        coordinates = tuple(range(dimension))
        swap = tuple(i ^ 1 for i in coordinates)
        for width in (1, 2, 3, 4):
            markets = [
                (Fraction(rng.randint(1, 11), rng.randint(1, 8)),
                 [(rng.randrange(dimension), rng.randrange(-8, 9)) for _ in range(count)])
                for count in (0, 1, width, width, width, width)
            ]

            def value(prices):
                return sum(weight * max([0] + [bid - prices[i] for i, bid in slots])
                           for weight, slots in markets)

            def lifted(prices):
                return value(prices) + value(tuple(-prices[j] for j in swap))

            point = tuple(rng.randrange(-5, 6) for _ in coordinates)
            base = lifted(point)
            for step in (-16, -3, -1, 1, 4, 16):
                loss, gain = neighborhood_capacities(value, point, step, width, swap)
                for selected in subsets(coordinates, dimension):
                    assert delta_from_capacities(loss, gain, set(selected)) == (
                        lifted(change(point, selected, step)) - base
                    )
                    checked += 1
    print(f"{checked} exact neighborhood changes reconstructed from value queries")


if __name__ == "__main__":
    verify()
