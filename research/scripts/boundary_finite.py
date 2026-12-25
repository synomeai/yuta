"""Exact checks on finite machines. All prefixes and suffixes, initial state 0."""
from itertools import product
from collections import Counter


def closure(seed, successors):
    seen = set(seed)
    todo = list(seen)
    while todo:
        for item in successors(todo.pop()):
            if item not in seen:
                seen.add(item)
                todo.append(item)
    return seen


def verify(n, m):
    states, letters = range(n), range(m)
    cuts = [set(i for i in letters if mask >> i & 1)
            for mask in range(1, 1 << (m-1))]
    count = Counter()
    for t in product(list(product(states, repeat=n)), repeat=m):
        reach = closure([0], lambda s: (f[s] for f in t))
        # Pair of runs with identical projections to k, allowing independent
        # insertions outside k. Tests local decision without using edge tests.
        def twins(k):
            def step(pair):
                x, y = pair
                for i, f in enumerate(t):
                    if i in k:
                        yield f[x], f[y]
                    else:
                        yield f[x], y
                        yield x, f[y]
            return closure([(0, 0)], step)

        # Compare the actual run with concatenation of the two projected logs.
        # State of second log is its transformation on ALL possible inputs.
        def ordered(k):
            def step(triple):
                s, x, u = triple
                for i, f in enumerate(t):
                    if i in k:
                        yield f[s], f[x], u
                    else:
                        yield f[s], x, tuple(f[j] for j in u)
            return {(s, u[x]) for s, x, u in
                    closure([(0, 0, tuple(states))], step)}

        pairs = [(k, set(letters)-k, ordered(k), twins(k), twins(set(letters)-k))
                 for k in cuts]
        for out in product(range(2), repeat=n):
            # Least distinguishability relation under arbitrary common suffix.
            diff = {(x,y) for x in states for y in states if out[x] != out[y]}
            immediate = diff.copy()
            while True:
                new = {(x,y) for x in states for y in states
                       if any((f[x], f[y]) in diff for f in t)} - diff
                if not new:
                    break
                diff |= new
            deps = {i for i,f in enumerate(t) if any((s,f[s]) in diff for s in reach)}
            def conflicts(d):
                return {(i,j) for i,f in enumerate(t) for j,g in enumerate(t)
                        if any((g[f[s]],f[g[s]]) in d for s in reach)}
            edges = conflicts(diff)
            now = conflicts(immediate)
            count['machines'] += 1
            for k, r, sorted_pairs, left, right in pairs:
                def cut(es):
                    return not any(i in k and j in r for i,j in es)
                joint = sorted_pairs.isdisjoint(immediate)
                private = left.isdisjoint(immediate) or right.isdisjoint(immediate)
                assert cut(edges) == joint
                assert (deps <= k) == left.isdisjoint(immediate)
                assert (deps <= r) == right.isdisjoint(immediate)
                assert not private or joint
                count['private' if private else 'joint_only' if joint else 'ordered'] += 1
                count['missed_by_now'] += cut(now) and not joint
    return dict(count)


if __name__ == '__main__':
    for size in [(2, 3), (3, 2)]:
        print(size, verify(*size))


def permissions():
    # -1 means forbidden. A refused attempt leaves state unchanged.
    stats = Counter()
    for raw in product(list(product(range(-1,3), repeat=3)), repeat=2):
        def run(i, x):
            return x if raw[i][x] < 0 else raw[i][x]
        # Global vs two local copies. Compare availability at every prefix,
        # independently of comparing sets of legal words.
        def step(z):
            x,l,r = z
            yield run(0,x), run(0,l), r
            yield run(1,x), l, run(1,r)
        all_states = closure([(0,0,0)], step)
        legal = closure([(0,0,0)], lambda z: (t for i,t in enumerate(step(z))
                                              if raw[i][z[0]] >= 0))
        def agrees(seen):
            return all((raw[i][x]>=0) == (raw[i][u]>=0)
                       for x,l,r in seen for i,u in enumerate((l,r)))
        assert agrees(all_states) == agrees(legal)
        stats['local' if agrees(legal) else 'cross'] += 1
    print("guards", dict(stats))


if __name__ == '__main__':
    permissions()
