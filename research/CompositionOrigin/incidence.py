"""Finite cross-check of Incidence.rigid. Each column is a set of objects."""
from collections import defaultdict


def subsets(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def rigid(order):
    for y in range(len(order)):
        outside = sum(1 << x for x, row in enumerate(order) if not (row >> y & 1))
        if not any(order[x] & outside == outside for x in subsets(outside)):
            return False
    return True


def count(n):
    # Bit i of a family indicates the presence of column i.
    top = (1 << n) - 1
    closures = [1 << top]  # empty intersection
    groups = defaultdict(set)
    for family in range(1 << (top + 1)):
        if family:
            bit = family & -family
            col = bit.bit_length() - 1
            previous = closures[family ^ bit]
            closed = previous
            for member in subsets(previous):
                closed |= 1 << (col & member)
            closures.append(closed)
        # Independently compute the replacement order from raw tests.
        order = [top] * n
        for col in subsets(family):
            for x in subsets(col):
                order[x] &= col
        groups[tuple(order)].add(closures[family])
    assert all(rigid(r) == (len(g) == 1) for r, g in groups.items())
    sizes = [len(g) for g in groups.values()]
    return n, len(closures), len(set(closures)), len(groups), sizes.count(1), max(sizes)


if __name__ == "__main__":
    print("objects families closures orders rigid max_fibre")
    for size in range(1, 5):
        print(*count(size))
