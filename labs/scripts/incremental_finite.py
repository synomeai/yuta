"""Independent finite checks for semantic types, supports and invalidation."""
from itertools import product
from collections import Counter


def minimal(sets):
    return {s for s in sets if not any(t != s and t & s == t for t in sets)}


def classes():
    stats = Counter()
    for rows in product(range(8), repeat=3):
        def objects(q):
            return sum(1 << i for i,r in enumerate(rows) if r & q == q)
        def tests(p):
            return sum(1 << j for j in range(3)
                       if all(r >> j & 1 for i,r in enumerate(rows) if p >> i & 1))
        safe = {(p,q) for p,q in product(range(8),repeat=2)
                if all((not (p >> i & 1 and q >> j & 1)) or r >> j & 1
                       for i,r in enumerate(rows) for j in range(3))}
        maximal = {(p,q) for p,q in safe if not any(
            (p|u,q|v) == (u,v) and (p,q) != (u,v) for u,v in safe)}
        assert maximal == {(objects(q),q) for q in range(8) if tests(objects(q)) == q}
        closed = {objects(q) for q in range(8)}
        upper = {p for p in range(8) if all(
            not (p >> x & 1 and rows[x] & rows[y] == rows[x]) or p >> y & 1
            for x,y in product(range(3),repeat=2))}
        assert closed <= upper
        stats['tables'] += 1
        stats['needs_unions'] += bool(upper - closed)
        stats['overlap'] += any(p & q and p & q not in (p,q) for p in closed for q in closed)
    print('types',dict(stats))


def deps():
    stats = Counter()
    for dom in range(1,256):
        worlds = [w for w in range(8) if dom >> w & 1]
        for labels in product((0,1), repeat=len(worlds)):
            bad = {x^y for x,u in zip(worlds,labels) for y,v in zip(worlds,labels) if u!=v}
            support = {s for s in range(8) if all(s & d for d in bad)}
            assert support == {s for s in range(8)
                if len({(w&s,v) for w,v in zip(worlds,labels)}) == len({w&s for w in worlds})}
            mins = minimal(support)
            stats['specs'] += 1
            stats['multiple_minimum'] += sum(s.bit_count()==min(t.bit_count() for t in mins)
                                               for s in mins)>1
            if dom == 255:
                assert mins == {sum(d for d in bad if d.bit_count()==1)}
                stats['full'] += 1
    print('supports',dict(stats))


def invalidation():
    # Three result columns. Each new world is a complete vector of checker answers.
    stats = Counter()
    for mask in range(1,256):
        possible = [w for w in range(8) if mask >> w & 1]
        for old in range(8):
            dirty = 0
            for w in possible:
                dirty |= old^w
            valid = {redo for redo in range(8)
                     if all(((old & ~redo) | (w & redo)) == w for w in possible)}
            assert minimal(valid) == {dirty}
            stats['scenarios'] += 1
            stats['can_skip'] += dirty != 7
    print('invalidation',dict(stats))


def age():
    thresholds = [18,20,65]
    profiles = {tuple(x>=t for t in thresholds) for x in range(128)}
    for m in [18,65]:
        tests = [t for t in thresholds if t<=m]
        future = {tuple(x+k>=t for k in range(128) for t in tests) for x in range(128)}
        assert len(future)==m+1
        print('updatable age',tests,len(future))
    assert len(profiles)==4


if __name__ == '__main__':
    classes()
    deps()
    invalidation()
    age()
