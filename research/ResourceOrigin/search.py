"""Explore which distinctions survive permission, substitution and branching."""
from itertools import product
from collections import Counter

D=[(l,r) for l in range(3) for r in range(l+1)]
weights=[d for d in D if d!=(2,1)]
def fits(m,d):
    if m[0]<2:
        return m==d
    return m[1]>0 or d[1]==0

def sig(d):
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
        classes.setdefault(sig(d),[]).append(d)
    print('permission classes',list(classes.values()))
    assert len(classes)==5
    seen={}
    for x,y in product(raw(6),repeat=2):
        for op,z in [('sum',x+y),('sub',tuple(a*b for a in x for b in y))]:
            key=op,sig(grade(x)),sig(grade(y))
            assert seen.setdefault(key,sig(grade(z)))==sig(grade(z))
    print('word pairs',127**2,'operation entries',len(seen))
    rows=list(product(D,D))
    counts=Counter()
    for size in range(4):
        for arms in product(rows,repeat=size):
            key=tuple((sig(p),s) for p,s in arms)
            res=branches(arms)
            assert seen.setdefault(key,sig(res))==sig(res)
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
