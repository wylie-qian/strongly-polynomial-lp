"""Build one signed market cut by scanning cells with local value oracles.

Each (slots, value) pair declares up to four distinct global signed coordinates.
value(prices) returns that cell's contribution to G, in the declared slot order.
It includes the cell's full wealth and multiplicities. The caller supplies this
exact callback; counting the integer points in a history cell is a separate task.
"""
if __package__:
    from . import market_capacity
else:
    import market_capacity

change = market_capacity.change
invert_small_subsets = market_capacity.invert_small_subsets


def _add_local_weights(total, global_keys, value, point, magnitude):
    local = tuple(range(len(point)))
    base = value(point)

    def contained(subset):
        return base - value(change(point, subset, magnitude))

    for subset, weight in invert_small_subsets(local, len(local), contained).items():
        edge = tuple(sorted(global_keys[i] for i in subset))
        total[edge] = total.get(edge, 0) + weight


def cell_neighborhood_capacities(cells, point, step, swap):
    """Sum all-selected losses and any-selected gains for one signed step.

    Uses at most 2 * 2**len(slots) local value calls per cell. Output keys
    are sorted global coordinate tuples, as in neighborhood_capacities.
    """
    dimension = len(point)
    if (not step or len(swap) != dimension
            or any(not 0 <= j < dimension or swap[j] != i
                   for i, j in enumerate(swap))):
        raise ValueError("expected a nonzero step and a coordinate involution")
    magnitude = abs(step)
    loss, gain = {}, {}
    for slots, value in cells:
        slots = tuple(slots)
        if (len(slots) > 4 or len(set(slots)) != len(slots)
                or any(not 0 <= i < dimension for i in slots)):
            raise ValueError("expected at most four distinct signed coordinates")
        if not slots:
            continue
        paired = tuple(swap[i] for i in slots)
        direct = tuple(point[i] for i in slots)
        reflected = tuple(-point[i] for i in paired)
        if step > 0:
            loss_keys, loss_start = slots, direct
            gain_keys, gain_start = paired, reflected
        else:
            loss_keys, loss_start = paired, reflected
            gain_keys, gain_start = slots, direct
        # All selected on the gaining copy gives its highest value. Omitting
        # selected coordinates drops their utility by raising those local prices.
        gain_full = tuple(p - magnitude for p in gain_start)
        _add_local_weights(loss, loss_keys, value, loss_start, magnitude)
        _add_local_weights(gain, gain_keys, value, gain_full, magnitude)
    return loss, gain


def verify():
    from fractions import Fraction
    from random import Random
    delta_from_capacities = market_capacity.delta_from_capacities
    neighborhood_capacities = market_capacity.neighborhood_capacities
    subsets = market_capacity.subsets

    rng = Random(20261127)
    directions = masks = total_queries = cell_visits = 0
    for dimension in (2, 4, 6, 8):
        indices = tuple(range(dimension))
        # A general matching tests the relabeling independently of slot order.
        pairs = rng.sample(indices, dimension)
        swap = list(indices)
        for a, b in zip(pairs[::2], pairs[1::2]):
            swap[a], swap[b] = b, a

        def make_oracle(width):
            menus = []
            for _ in range(4):
                slots = [(rng.randrange(width), Fraction(rng.randrange(-12, 13), 3))
                         for _ in range(rng.randrange(5))] if width else []
                menus.append((Fraction(rng.randrange(1, 8), rng.randrange(1, 6)), slots))

            def evaluate(prices):
                return sum(weight * max([0] + [bid - prices[i] for i, bid in menu])
                           for weight, menu in menus)
            return evaluate

        cells = []
        for width in (0, 1, 2, 3, 4, 4):
            width = min(width, dimension)
            slots = tuple(rng.sample(indices, width))
            cells.append((slots, make_oracle(width)))
        # Same global support in a different local order, with a new oracle.
        slots = cells[-1][0][::-1]
        cells.append((slots, make_oracle(len(slots))))

        def full(prices):
            return sum(value(tuple(prices[i] for i in slots)) for slots, value in cells)

        def lifted(prices):
            return full(prices) + full(tuple(-prices[j] for j in swap))

        point = tuple(Fraction(rng.randrange(-9, 10), 2) for _ in indices)
        for step in (Fraction(-7, 2), -1, Fraction(1, 2), 5):
            counts = [0] * len(cells)
            visits = []

            def counted_cell(index, value):
                def counted(prices):
                    counts[index] += 1
                    return value(prices)
                return counted

            def stream():
                for index, (slots, value) in enumerate(cells):
                    visits.append(index)
                    yield slots, counted_cell(index, value)

            local = cell_neighborhood_capacities(stream(), point, step, swap)
            global_result = neighborhood_capacities(full, point, step, 4, swap)
            assert local == global_result
            assert visits == list(range(len(cells)))
            for (slots, _), count in zip(cells, counts):
                assert count == (2 * 2**len(slots) if slots else 0)
            base = lifted(point)
            for selected in subsets(indices, dimension):
                difference = lifted(change(point, selected, step)) - base
                assert delta_from_capacities(*local, set(selected)) == difference
                masks += 1
            cell_visits += len(visits)
            total_queries += sum(counts)
            directions += 1
    print(f"{directions} signed cuts matched global inversion, {masks} exact cut values, "
          f"{cell_visits} cell visits, {total_queries} bounded local queries")


if __name__ == "__main__":
    verify()
