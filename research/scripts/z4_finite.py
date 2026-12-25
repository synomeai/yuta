"""Small independent checks of ordered substitution and its projections."""
from itertools import product, permutations
import json


def words(alphabet, limit):
    return [w for k in range(limit + 1) for w in product(alphabet, repeat=k)]


def fill(w, s):
    return tuple((j, a and b) for i, a in w for j, b in s[i])


def count(w):
    return tuple((min(2, sum(i == j for i, _ in w)),
                  min(2, sum(i == j and b for i, b in w))) for j in range(2))


def act(columns, d):
    return tuple(tuple(min(2, sum(columns[k][j][p] * d[k][p] for k in range(2)))
                       for p in range(2)) for j in range(2))


def visible(w):
    return tuple(i for i, b in w if b)


def wires():
    events = list(product(range(2), (False, True)))
    domain = words(events, 3)
    images = list(product(words(events, 2), repeat=2))
    grades = set()
    tests = 0
    for s in images:
        columns = tuple(map(count, s))
        for w in domain:
            x = fill(w, s)
            assert count(x) == act(columns, count(w))
            assert visible(x) == tuple(j for i in visible(w) for j in visible(s[i]))
            grades.update(count(x))
            tests += 1
    assert len(grades) == 6
    small = list(product(words(events, 1), repeat=2))
    nested = 0
    for s, t in product(small, repeat=2):
        st = tuple(fill(v, t) for v in s)
        for w in domain:
            assert fill(fill(w, s), t) == fill(w, st)
            nested += 1
    return dict(matrix_and_erasure=tests, grades=sorted(grades), nested=nested)


def swap():
    total = passed = 0
    for cells in product(range(2), repeat=2):
        for indices in product(range(2), repeat=2):
            for order in permutations(range(2)):
                total += 1
                actual = tuple(cells[indices[j]] for j in order)
                passes = len(set(indices)) == 2 and actual == tuple(cells[j] for j in indices[::-1])
                passed += passes
    assert (total, passed) == (32, 12)
    return dict(tests=total, distinct_and_swapped=passed)


def loans():
    groups = {}
    for a, b in product('AB', repeat=2):
        for i in range(3):
            w = [a, b]
            w.insert(i, 'W')
            pending = set('AB')
            for e in w:
                if e == 'W' and not pending:
                    continue
                if e not in pending:
                    ok = False
                    break
                pending.remove(e)
            else:
                ok = not pending
            key = (w.count('A'), w.count('B'), 'W')
            groups.setdefault(key, {})[''.join(w)] = ok
    mixed = [g for g in groups.values() if len(set(g.values())) > 1]
    assert len(mixed) == 1 and sum(mixed[0].values()) == 2
    return dict(tests=12, groups=len(groups), ambiguous=mixed)


def codec():
    passed = total = 0
    for old, new in product(permutations(range(4)), repeat=2):
        decode = new.index
        ok = all(decode(old[i]) == i for i in range(4))
        assert ok == (old == new)
        passed += ok
        total += 1
    assert (total, passed) == (576, 24)
    return dict(pairs=total, compatible=passed)


if __name__ == '__main__':
    print(json.dumps(dict(wires=wires(), E4=swap(), E6=loans(), E9=codec()), indent=2))
