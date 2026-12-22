"""Finite cross-check of UG1–UG6. 2 means saturated many."""
from itertools import product

grades = [(a, b) for a in range(3) for b in range(a + 1)]
zero, erased, linear, ghost, mixed, full = grades
legacy = [q for q in grades if q != mixed]


def below(x, y):
    return all(a <= b for a, b in zip(x, y))


def accepts(q):
    return frozenset(x for x in grades if all(a == 2 or a == b for a, b in zip(q, x)))


def combine(op, x, y):
    return tuple(min(2, op(a, b)) for a, b in zip(x, y))


def add(x, y):
    return combine(int.__add__, x, y)


intervals = {(lo, hi): frozenset(x for x in grades if below(lo, x) and below(x, hi))
             for lo, hi in product(grades, repeat=2) if below(lo, hi)}
assert len(set(intervals.values())) == len(intervals)
for q in grades:
    assert accepts(q) in intervals.values()
assert {add(linear, x) for x in accepts(ghost)} == accepts(mixed)
print("intervals", len(intervals), "canonical", len(set(map(accepts, grades))))
for op in (int.__add__, int.__mul__):
    exact = 0
    for a, b in product(grades, repeat=2):
        actual = {combine(op, x, y) for x, y in product(accepts(a), accepts(b))}
        abstract = accepts(combine(op, a, b))
        assert actual <= abstract
        exact += actual == abstract
    print(op.__name__, "exact", exact, "widened", 36-exact)

bad = []
for q, x in product(grades, repeat=2):
    if not below(x, q):
        continue
    old = q[0] == 2 or x[0] == 0
    twice = below(add(x, x), q)
    if old != twice:
        bad.append((q, x))
assert bad == [(mixed, linear), (mixed, mixed)]
print("capture mismatches within ceiling", bad)
