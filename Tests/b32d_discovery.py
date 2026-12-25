"""Independent finite oracle for goal discovery (docs/b32d.md, tag archive/old-docs)."""
from collections import Counter
from itertools import product


def binary():
    # Three allowed results and one failure. Every row is ordered.
    sets = [frozenset([0] + [i for i in (1, 2) if i & mask]) for mask in range(4)]
    pairs = {s: [3*x+y for x in s for y in s] for s in sets}
    counts = Counter()
    for op in product(range(4), repeat=9):
        contracts = [s for s in sets if all(op[i] in s for i in pairs[s])]
        reachable = sets[0]
        while 3 not in reachable:
            more = reachable.union(op[i] for i in pairs[reachable])
            if more == reachable:
                break
            reachable = more
        assert bool(contracts) == (3 not in reachable)
        if not contracts:
            counts["unsafe"] += 1
            continue
        assert reachable == frozenset.intersection(*contracts)
        counts["safe"] += 1
        counts["needs_strengthening"] += sets[-1] not in contracts
        counts["multiple_maximal"] += frozenset.union(*contracts) not in contracts
    assert counts["safe"] + counts["unsafe"] == 4**9
    print("binary", dict(counts))


def unary():
    rounds = Counter()
    for op in product(range(6), repeat=5):
        s = set(range(5))
        n = 0
        while True:
            nxt = {x for x in s if op[x] in s}
            if nxt == s:
                break
            s = nxt
            n += 1
        for x in range(5):
            seen = set()
            y = x
            while y != 5 and y not in seen:
                seen.add(y)
                y = op[y]
            assert (x in s) == (y != 5)
        rounds[n] += 1
    assert sum(rounds.values()) == 6**5
    print("unary rounds", dict(sorted(rounds.items())))


if __name__ == '__main__':
    unary()
    binary()
