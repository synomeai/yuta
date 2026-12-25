"""Z2 v1. Exhaustive bounded candidates and observation collisions. No yuta imports."""
from collections import Counter
from itertools import product, permutations
import json


def words(alphabet, maximum):
    for k in range(maximum + 1):
        yield from product(alphabet, repeat=k)


# Every generator yields (candidate, exact verdict, deliberately weaker observation).
def addition():
    for x, y in product(range(4), repeat=2):
        for z in range(7):
            yield (x, y, z), x+y == z, (x, y, z % 2)


def access():
    for xs in words((0, 1), 3):
        for n, i in product(range(5), range(4)):
            yield (xs, n, i), n == len(xs) and i < n, (xs, i)


def sorting():
    for xs in words((0, 1, 2), 3):
        for ys in product((0, 1, 2), repeat=len(xs)):
            ordered = all(a <= b for a, b in zip(ys, ys[1:]))
            yield (xs, ys), ordered and Counter(xs) == Counter(ys), (xs, len(ys), ordered)


def swap():
    for before, after in product(product((0, 1), repeat=2), repeat=2):
        for i, j in product(range(2), repeat=2):
            ok = i != j and after == before[::-1]
            yield (before, i, j, after), ok, (before[i], before[j], after[i], after[j])


def files():
    for gen, handle in product(range(2), repeat=2):
        for ops in words('RC', 3):
            ok = handle == gen and ops[-1:] == ('C',) and ops.count('C') == 1
            yield (gen, handle, ops), ok, (gen, ops)


def loans():
    # The initial owner has lent out two independent read tokens.
    for ops in words(('A', 'B', 'W'), 3):
        pending = {'A', 'B'}
        ok = True
        for op in ops:
            if op == 'W':
                ok &= not pending
            elif op in pending:
                pending.remove(op)
            else:
                ok = False
        yield ops, ok and not pending, tuple('R' if op != 'W' else op for op in ops)


def mutex():
    # A/B enter, a/b leave. Observe the net occupancy only.
    for ops in words('AaBb', 4):
        owner, ok = None, True
        for op in ops:
            if op.isupper():
                ok &= owner is None
                owner = op
            else:
                ok &= owner == op.upper()
                owner = None
        net = sum(1 if op.isupper() else -1 for op in ops)
        yield ops, ok and owner is None, (len(ops), net)


def protocol():
    # At t=0 send a request. The peer must answer by t=2. Late replies fail.
    for req in range(2):
        for trace in product((None, 0, 1), repeat=3):
            replies = [(t, r) for t, r in enumerate(trace, 1) if r is not None]
            ok = len(replies) == 1 and replies[0][0] <= 2 and replies[0][1] == req
            yield (req, trace), ok, (req, tuple(x is not None for x in trace))


def codecs():
    # A version is a permutation and its inverse. All messages are reachable.
    for old, new in product(permutations(range(3)), repeat=2):
        old_ok = all(old.index(old[x]) == x for x in range(3))
        new_ok = all(new.index(new[x]) == x for x in range(3))
        ok = all(new.index(old[x]) == x for x in range(3))
        yield (old, new), ok, (old_ok, new_ok)


def drivers():
    # Old driver has one pending request. Drain(old), switch, use(new).
    for ops in words(('D', 'S', 'U'), 4):
        pending, generation, ok = True, 0, True
        for op in ops:
            if op == 'D':
                ok &= pending and generation == 0
                pending = False
            if op == 'S':
                ok &= not pending and generation == 0
                generation = 1
            if op == 'U':
                ok &= generation == 1
        yield ops, ok and generation == 1, (pending, generation)


CASES = (addition, access, sorting, swap, files, loans, mutex, protocol, codecs, drivers)


# Separate reference characterizations on these finite domains.
def reference(i, row):
    if i == 1:
        x, y, z = row
        for _ in range(y):
            x += 1
        return x == z
    if i == 2:
        xs, n, index = row
        return (n, index) in [(len(xs), j) for j, _ in enumerate(xs)]
    if i == 3:
        return sorted(row[0]) == list(row[1])
    if i == 4:
        a, l, r, b = row
        return {l, r} == {0, 1} and (b[r], b[l]) == (a[l], a[r])
    if i == 5:
        gen, handle, ops = row
        return gen == handle and ''.join(ops) in {'C', 'RC', 'RRC'}
    if i == 6:
        return ''.join(row) in {'AB', 'BA', 'ABW', 'BAW'}
    if i == 7:
        return len(row) % 2 == 0 and all(a+b in {'Aa', 'Bb'} for a,b in zip(row[::2], row[1::2]))
    if i == 8:
        req, seq = row
        return seq in {(req, None, None), (None, req, None)}
    if i == 9:
        return row[0] == row[1]
    if i == 10:
        return ''.join(row) in {'DS', 'DSU', 'DSUU'}
    raise ValueError(i)


def check(i, rows):
    buckets = {}
    seen = set()
    counts = Counter()
    for candidate, valid, view in rows:
        assert candidate not in seen
        assert valid == reference(i, candidate), (i, candidate, valid)
        seen.add(candidate)
        counts[valid] += 1
        buckets.setdefault(view, {}).setdefault(valid, candidate)
    collisions = [row for row in buckets.values() if len(row) == 2]
    assert collisions and counts[True] and counts[False]
    example = collisions[0]
    return dict(accepted=counts[True], rejected=counts[False],
                ambiguous_views=len(collisions), yes=example[True], no=example[False])


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions")
    report = {f'E{i}': check(i, gen()) for i, gen in enumerate(CASES, 1)}
    print(json.dumps(report, ensure_ascii=False, indent=2))
