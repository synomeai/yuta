"""Finite fragment of Claims3. Run with python3 -B research/scripts/exchange-relation/search3.py."""
from itertools import product
from random import Random
from search2 import spans

# start = 0, command : State -> (Key -> Key) -> (State, Bool)
# A callback splits its input and returns a constant constructor in each arm.
states = range(2)
keys = range(3)
jobs = list(product(keys, repeat=3))
fits = [[k for k in jobs if max(k[:n]) < n] for n in (1, 2, 3)]
pairs = [[(k, l) for k in ks for l in ks if k[:i+1] == l[:i+1]]
         for i, ks in enumerate(fits)]
rng = Random(723)


def version(i):
    valid = {0, rng.randrange(2)}
    op = {}
    for s in states:
        arg = rng.randrange(i+1)
        table = [rng.choice(list(product(states, repeat=2))) for _ in keys]
        if rng.randrange(2):
            table = [table[0]] * 3
        op[s] = {k: table[k[arg]] for k in jobs}
    return valid, op


def edge(i, v, w):
    r = {(0, 0)} | {p for p in product(v[0], w[0]) if rng.randrange(2)}
    m = tuple(rng.randrange(2) for _ in states)
    if any((s, m[s]) not in r for s in v[0]):
        return None
    for s, t in r:
        for k, l in pairs[i]:
            a, x = v[1][s][k]
            b, y = w[1][t][l]
            if x != y or (a, b) not in r:
                return None
    return m


def check(vs, moves):
    # Least closure of start, step and move, retaining a flag for a completed
    # callback that would fail Fits in the next version.
    reached = [{(0, False)} for _ in vs]
    seen_bad_past = False
    for i, (valid, op) in enumerate(vs):
        todo = list(reached[i])
        while todo:
            s, past = todo.pop()
            if i < 2:
                assert s in valid
                reached[i+1].add((moves[i][s], past))
                if i == 1 and past:
                    seen_bad_past = True
            for k in fits[i]:
                item = (op[s][k][0], past or (i == 0 and k not in fits[1]))
                if item not in reached[i]:
                    reached[i].add(item)
                    todo.append(item)

    # Explore every shared suffix by product-state closure. Each migration
    # narrows the jobs available from then on, including zero-step moves.
    for base, starts in enumerate(reached):
        todo = [(base, s, s) for s, _ in starts]
        seen = set()
        while todo:
            i, s, t = todo.pop()
            if (i, s, t) in seen:
                continue
            seen.add((i, s, t))
            if i < 2:
                todo.append((i+1, s, moves[i][t]))
            for k in fits[base]:
                if all(k in fits[j] for j in range(base+1, i+1)):
                    a, x = vs[base][1][s][k]
                    b, y = vs[i][1][t][k]
                    assert x == y, (base, i, s, t, k, vs, moves)
                    todo.append((i, a, b))
    return seen_bad_past


if __name__ == "__main__":
    spans()
    assert [((0, 2, 0) in ks) for ks in fits] == [True, False, True]
    passed = past = proper = 0
    for _ in range(100000):
        vs = [version(i) for i in range(3)]
        m = edge(0, *vs[:2])
        if m is None:
            continue
        n = edge(1, *vs[1:])
        if n is None:
            continue
        past += check(vs, [m, n])
        passed += 1
        proper += len(vs[1][0]) == 1
    print("grown: 100000 triples, passing", passed, "non-fitting past", past,
          "proper middle Valid", proper)
    assert past and proper
