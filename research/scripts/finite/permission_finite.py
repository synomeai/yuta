"""Independent finite checks for the current five modes and the ticket model."""
from itertools import combinations, product

grades = [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)]
bounds = {
    "index": ((0, 0), (0, 0)),
    "erased": ((1, 0), (1, 0)),
    "linear": ((1, 1), (1, 1)),
    "ghostReuse": ((0, 0), (2, 0)),
    "reuse": ((0, 0), (2, 2)),
}


def fits(mode, d):
    lo, hi = bounds[mode]
    return all(a <= x <= b for a, x, b in zip(lo, d, hi))


def minimal():
    for size in range(len(grades) + 1):
        tests = [xs for xs in combinations(range(len(grades)), size)
                 if len({tuple(fits(m, grades[i]) for i in xs) for m in bounds}) == len(bounds)]
        if tests:
            return tests


def capture():
    slots = [(m, d) for m, (_, hi) in bounds.items() for d in grades
             if all(x <= y for x, y in zip(d, hi))]
    checked = passed = 0
    for frame in product(slots, repeat=3):
        allowed = all(bounds[m][1][0] == 2 or d[0] == 0 for m, d in frame)
        for calls in (2, 3, 9):
            actual = all(min(2, calls*x) <= y for m, d in frame for x, y in zip(d, bounds[m][1]))
            assert allowed == actual
            checked += 1
            passed += actual
    return checked, passed


def rights():
    # A protocol can permit discard without copying, or copying without discard.
    profiles = set()
    for drop, copy in product((False, True), repeat=2):
        ok = []
        for uses in range(5):
            ok.append(any(1 + minted == uses + discarded
                          for minted in (range(5) if copy else [0])
                          for discarded in (range(5) if drop else [0])))
        profiles.add(tuple(ok))
    assert len(profiles) == 4
    return sorted(''.join(str(int(x)) for x in p) for p in profiles)


if __name__ == "__main__":
    assert (0, 1, 2) in minimal()
    print("minimum distinguishing subsets", minimal())
    print("three-slot repetition checks, permitted", capture())
    print("abstract structural policies, uses 0..4", rights())
