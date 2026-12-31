"""Explore which distinctions survive permission, substitution and branching."""
from itertools import product
from collections import Counter
from functools import cache

D=[(l,r) for l in range(3) for r in range(l+1)]
# index and copied agree on bills. The mark is a separate type premise.
grants = ((0,0), *D)
coarse = tuple(m for m in grants if m != (2,1))
def fits(m,d):
    if m[0]<2:
        return m==d
    return m[1] == 2 or d[1] == m[1]

@cache
def sig(d, weights=grants):
    return tuple(fits(m,d) for m in weights)

def branches(rows):
    def cost(i):
        if all(p[i]==0 for p,s in rows):
            return 0
        return 1 if all(p[i]+s[i]==1 for p,s in rows) else 2
    l,r=cost(0),cost(1)
    return (l,r) if r<=l else (2,2)

def raw(n):
    for k in range(n+1):
        yield from product((0,1),repeat=k)
def grade(w):
    return min(len(w),2), min(sum(w),2)

def main():
    classes={}
    for d in D:
        classes.setdefault(sig(d,coarse),[]).append(d)
    print('without mixed',list(classes.values()))
    assert len(classes)==5
    assert classes[sig((2,1),coarse)] == [(2,1),(2,2)]
    assert len({sig(d) for d in D}) == len(D)
    print("all grants distinguish all six bills")
    for mask in product((False,True),repeat=len(grants)):
        selected = tuple(m for m,take in zip(grants,mask) if take)
        factors = all(len({sig(x,selected) for x in group}) == 1 for group in classes.values())
        assert factors == ((2,1) not in selected)
    print('all 128 grant subsets checked')
    seen={}
    for x,y in product(raw(6),repeat=2):
        for op,z in [('sum',x+y),('sub',tuple(a*b for a in x for b in y))]:
            for tests in (coarse, grants):
                key=op,sig(grade(x),tests),sig(grade(y),tests)
                result=sig(grade(z),tests)
                assert seen.setdefault(key,result)==result
    print('word pairs',127**2,'operation entries',len(seen))
    rows=list(product(D,D))
    counts=Counter()
    for size in range(4):
        for arms in product(rows,repeat=size):
            res=branches(arms)
            for tests in (coarse, grants):
                key=tests,tuple((sig(p,tests),s) for p,s in arms)
                result=sig(res,tests)
                assert seen.setdefault(key,result)==result
            counts[size]+=1
    print('branch cases',dict(counts))
    # Alternatives to the current local conventions
    for x in [(0,0),(1,0),(1,1),(2,1),(2,2)]:
        print(x,'total only',x[0],'live only',x[1],'at most once live',x[1]<=1)
    assert branches([((0,0),(0,0)),((1,1),(0,0))])==(2,2)
    assert branches([((1,0),(0,0)),((1,1),(0,0))])==(2,2)
    assert branches([((0,0),(1,1))])==(0,0)
    assert branches([((1,1),(1,1))])==(2,2)
if __name__=='__main__':
    main()
