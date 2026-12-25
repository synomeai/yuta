"""CS17–24. Exhaustive finite checks independent of Lean. No external packages."""
from collections import Counter, deque
from itertools import product, combinations


def tables():
    # Two bits per provider. A legal local edit flips exactly one bit.
    neighbors = [[i ^ (1 << j) for j in range(4)] for i in range(16)]
    squares = [(i, i ^ x, i ^ y, i ^ x ^ y)
               for i in range(16) for x in (4, 8) for y in (1, 2)]
    count = Counter()
    for mask in range(1 << 16):
        good = {i for i in range(16) if (mask >> i) & 1}
        left, right = {i >> 2 for i in good}, {i & 3 for i in good}
        rectangle = len(good) == len(left) * len(right)
        local = all(a not in good or b not in good or c not in good or d in good
                    for a, b, c, d in squares)
        components = []
        unseen = good.copy()
        while unseen:
            todo = [unseen.pop()]
            part = set(todo)
            while todo:
                for k in neighbors[todo.pop()]:
                    if k in unseen:
                        unseen.remove(k)
                        todo.append(k)
                        part.add(k)
            components.append(part)
        if local:
            # Every nonempty connected component must itself be rectangular.
            for part in components:
                assert all((x & 12 | y & 3) in part for x in part for y in part)
        if len(components) <= 1:
            assert local == rectangle
        assert not rectangle or local
        count[("empty" if not good else "connected" if len(components)==1 else "disconnected",
               local, rectangle)] += 1
    assert sum(count.values()) == 65536
    assert sum(n for (_,_,r),n in count.items() if r) == 226
    print("shape, local squares, independent, count")
    for key in sorted(count):
        print(*key, count[key])


def shortest(read, actions, pair):
    queue = deque([(pair, "")])
    seen = {pair}
    while queue:
        (s,t),word = queue.popleft()
        if read[s] != read[t]:
            return word
        for label,op in actions:
            p = op[s],op[t]
            if p not in seen:
                seen.add(p)
                queue.append((p,word+label))
    return None


def machines():
    S = range(3)
    functions = list(product(S,repeat=3))
    stats = Counter()
    for e,r in product(functions,repeat=2):
        actions = (("E",e),("R",r))
        for out in product(range(2),repeat=3):
            # Separately compute the coarsest stable observation partition.
            eq = {(s,t) for s,t in product(S,repeat=2) if out[s]==out[t]}
            while True:
                smaller = {(s,t) for s,t in eq if (r[s],r[t]) in eq and (e[s],e[t]) in eq}
                if smaller == eq:
                    break
                eq = smaller
            for pair in combinations(S,2):
                mixed = shortest(out,actions,pair)
                assert (mixed is None) == (pair in eq)
                pure = any(shortest(out,[a],pair) is not None for a in actions)
                stats["pure" if pure else "mixed-only" if mixed else "same"] += 1
    assert sum(stats.values()) == 17496
    assert stats["mixed-only"] == 0
    print("3 states:",dict(stats))


def four():
    # By relabeling fix the initial pair to (0,1). Distinct readouts at the
    # roots are already separated by the empty word. Constant readouts never
    # separate. Of the remaining six readouts keep one per complement pair.
    S = range(4)
    total = Counter()
    for e,r in product(product(S, repeat=4),repeat=2):
        a = (("E",e),("R",r))
        for read in [(0,0,0,1),(0,0,1,0),(0,0,1,1)]:
            if all(shortest(read,[op],(0,1)) is None for op in a):
                w = shortest(read,a,(0,1))
                if w is not None:
                    total[len(w)] += 2
    print("4 states, pair 0/1, mixed-only by shortest length:",dict(total))
    assert total[2] > 0
    edit,run,read = (0,2,2,3),(0,1,3,3),(0,0,0,1)
    a = (("E",edit),("R",run))
    assert all(shortest(read,[op],(0,1)) is None for op in a)
    assert shortest(read,a,(0,1)) == "ER"
    print("witness: ER")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    tables()
    machines()
    four()
