"""Compare a static free-slot count against exhaustive VM frame splits."""
from functools import cache
from itertools import product

# Inputs have no rights (-1), are shareable (0), or own a ticket (1).
@cache
def divides(frame):
    def options(x):
        if x == -1:
            return [(-1, -1)]
        return [(x, -1), (-1, x)] + ([(x, x)] if x == 0 else [])
    return tuple(tuple(zip(*pairs)) for pairs in product(*map(options, frame)))


@cache
def audit(tree, frame):
    if isinstance(tree, int):
        if tree == -1:
            return 1 not in frame
        return frame[tree] != -1 and all(i == tree or x != 1 for i, x in enumerate(frame))
    a, b = tree
    return any(audit(a, l) and audit(b, r) for l, r in divides(frame))


def leaves(tree):
    if isinstance(tree, int):
        return [tree]
    return leaves(tree[0]) + leaves(tree[1])


def trees(k):
    if k == 1:
        yield from range(-1, 3)
    for j in range(1, k):
        yield from product(trees(j), trees(k-j))


def main():
    total = passed = 0
    for k in range(1, 5):
        for tree in trees(k):
            events = leaves(tree)
            for frame in product(range(-1, 2), repeat=3):
                static = all(x == 0 or events.count(i) == (x == 1)
                             for i, x in enumerate(frame))
                if static != audit(tree, frame):
                    raise AssertionError((tree, frame))
                total += 1
                passed += static
    print('pair trees and frames', total, 'admitted', passed, 'rejected', total-passed)


if __name__ == '__main__':
    main()
