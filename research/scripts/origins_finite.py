"""Independent finite checks for T1–T8."""
from itertools import product
from collections import Counter


def profiles():
    # Two hidden indices, three possible plans. Each requirement is a bit table.
    worlds = range(2)
    tables = list(product(range(8),repeat=2))
    counts = Counter()
    for a,b in product(tables,repeat=2):
        if not (a[0]&a[1] and b[0]&b[1]):
            continue
        counts['separately_uniform'] += 1
        joint = [a[i]&b[i] for i in worlds]
        if not all(joint):
            continue
        counts['joint_when_visible'] += 1
        feasible = any(all(a[i]>>x & b[i]>>x & 1 for i in worlds) for x in range(3))
        assert feasible == bool(joint[0]&joint[1])
        counts['joint_when_hidden'] += feasible
    print('erasure',dict(counts))


def grades():
    ds = [(l,r) for l in range(3) for r in range(l+1)]
    def fits(d):
        l,r = d
        return (l==0, d==(1,0), d==(1,1), r==0, True)
    def brief(d):
        return (d[0],bool(d[1]))
    def operations(x,y):
        return [tuple(min(2,op(a,b)) for a,b in zip(x,y))
                for op in (int.__add__,int.__mul__,min,max)]
    for x,y in product(ds,repeat=2):
        assert (brief(x)==brief(y)) == (fits(x)==fits(y))
    for x,y,u,v in product(ds,repeat=4):
        if brief(x)==brief(u) and brief(y)==brief(v):
            assert list(map(brief,operations(x,y)))==list(map(brief,operations(u,v)))
    print('grades',len(ds),len(set(map(brief,ds))))


def induction():
    # All predicate transformers on a two-element set.
    counts = Counter()
    for t in product(range(4),repeat=4):
        fixed = [i for i in range(4) if t[i]==i]
        mono = all(x&y!=x or t[x]&t[y]==t[x] for x,y in product(range(4),repeat=2))
        mu = 3
        for i,o in enumerate(t):
            if i&o==o:
                mu &= i
        if mono:
            counts['monotone'] += 1
            assert mu in fixed and all(mu&x==mu for x in fixed)
            counts['multiple_fixed'] += len(fixed)>1
        else:
            counts['no_fixed'] += not fixed
            counts['failed_unfold'] += t[mu]!=mu
    print('induction',dict(counts))


def resources():
    # Two indistinguishable logical uses, allocation of two actual cells.
    # Distinct names map to two addresses. Each address has one exclusive permit.
    stats = Counter()
    for keys in product(range(2),repeat=2):
        for erased in product(range(2),repeat=2):
            for uses in product(range(3),repeat=2):
                linear = uses==(1,1)
                owner = all(sum(u for k,u in zip(keys,uses) if k==j)<=1 for j in range(2))
                if linear:
                    stats['legal' if owner else 'collision'] += 1
    print('two handles',dict(stats))


if __name__ == '__main__':
    profiles()
    grades()
    induction()
    resources()
