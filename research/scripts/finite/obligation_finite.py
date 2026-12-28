"""Independent finite model. Run with python3 research/scripts/finite/obligation_finite.py."""
from itertools import product, permutations
from collections import Counter


def words(size):
    for length in range(size + 1):
        yield from product(product(range(2), range(2)), repeat=length)


def grade(w):
    return tuple(min(2, sum(i == j and b >= phase for i, b in w))
                 for j in range(2) for phase in range(2))


def plug(w, s):
    return tuple((j, a & b) for i, a in w for j, b in s[i])


def matrix(w, s):
    x = grade(w)
    return tuple(min(2, sum(x[2*i+k%2] * grade(s[i])[k] for i in range(2)))
                 for k in range(4))


def accounting():
    checks = 0
    for w in words(3):
        for s in product(words(1), repeat=2):
            expected = matrix(w, s)
            for mask in product((0, 1), repeat=len(w)):
                d, r = [plug(tuple(e for e, t in zip(w, mask) if t == j), s)
                        for j in (0, 1)]
                assert Counter(d + r) == Counter(plug(w, s))
                assert tuple(min(2, x+y) for x, y in zip(grade(d), grade(r))) == expected
                checks += 1
    return checks


# One object, two generations. A right may move, a settled ticket cannot be revived.
def protocol():
    initial = ('new', 'new')
    states = {initial}
    edges = set()
    actions = {'new': ('caller',), 'caller': ('closure', 'paid', 'returned'),
               'closure': ('caller',), 'paid': (), 'returned': ()}
    todo = [initial]
    while todo:
        s = todo.pop()
        for i in range(2):
            for target in actions[s[i]]:
                if i == 1 and s[i] == 'new' and s[0] not in ('paid', 'returned'):
                    continue
                t = s[:i] + (target,) + s[i+1:]
                edges.add((s, t))
                if t not in states:
                    states.add(t)
                    todo.append(t)
                assert sum(x in ('caller', 'closure') for x in t) <= 1
                for j, x in enumerate(t):
                    assert (x != 'new') == (x in ('paid', 'returned')) + (x in ('caller', 'closure'))
                    if s[j] in ('paid', 'returned'):
                        assert x == s[j]
    assert (('caller', 'new'), ('closure', 'new')) in edges
    assert (('closure', 'new'), ('caller', 'new')) in edges
    assert (('paid', 'caller'), ('caller', 'paid')) not in edges
    # Same counts and same per-ID multiset, but only one valid order.
    valid = 0
    for p in permutations(('caller', 'closure', 'caller', 'returned')):
        chain = ('new',) + p
        valid += all(y in actions[x] for x, y in zip(chain, chain[1:]))
    assert valid == 2  # two labellings of the identical caller entries
    return len(states), len(edges)


if __name__ == '__main__':
    print('partitions with substitution', accounting())
    print('reachable states and transitions', protocol())
