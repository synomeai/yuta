"""Joint test. A row is the output pair of one child on the two keys.
Each of two parents owns a nonempty subset of the four row types.
A parent slot admits exact-one (0) or unrestricted (1) demand."""
from itertools import product
from collections import Counter

maps=list(product(range(2),repeat=2))
profiles=list(product(range(1,16),repeat=2))
policies=list(product(range(2),repeat=2))

def rows(mask):
    return [x for x in range(4) if mask>>x&1]

def transport(row,g):
    return sum(((row>>g[k])&1)<<k for k in range(2))

def convert(mask,g):
    return sum(1<<r for r in {transport(x,g) for x in rows(mask)})

def compatible(a,b):
    return sum(1<<i for i,g in enumerate(maps) if a & ~convert(b,g)==0)

def test():
    matrix={(a,b):compatible(a,b) for a,b in product(range(1,16),repeat=2)}
    counts=Counter()
    first={}
    for a,b in product(profiles,repeat=2):
        u,v,w,z=[matrix[x,y] for x,y in product(a,b)]
        counts['pairs']+=1
        if not ((u|v) and (w|z)):
            continue
        counts['per_parent']+=1
        if not ((u|v)&(w|z)):
            first.setdefault('key',(a,b))
            counts['key_gap']+=1
            continue
        counts['shared']+=1
        for c,d in product(policies,repeat=2):
            p,q,r,s=[m if d[y]<=c[x] else 0 for m,(x,y) in
                     zip((u,v,w,z),product(range(2),repeat=2))]
            counts['mode_tests']+=1
            # Brute force both outer functions, independently of nested elimination.
            ok=any(all(d[f[x]]<=c[x] and matrix[a[x],b[f[x]]]>>j&1 for x in range(2))
                   for f,j in product(maps,range(4)))
            assert ok==bool((p|q)&(r|s))
            if ok:
                counts['allowed']+=1
            elif (p|q) and (r|s):
                first.setdefault('joint',(a,b,c,d))
                counts['joint_gap']+=1
    print(dict(counts),first)

if __name__=='__main__':
    test()
