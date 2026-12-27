"""Small counterexample search, independent of the Lean proofs."""
from itertools import product

def maps(x,y):
    return product(range(y), repeat=x)

def rels(x,y):
    pairs = list(product(range(x),range(y)))
    for bits in product([False,True],repeat=x*y):
        yield [p for p,b in zip(pairs,bits) if b]

def callbacks(x,y,t,u,r,q):
    # k:X→T, p:T→X and corresponding l,q' on the other side
    for k,l in product(maps(x,t),maps(y,u)):
        if all((k[a],l[b]) in q for a,b in r):
            for p,s in product(maps(t,x),maps(u,y)):
                if all((p[a],s[b]) in r for a,b in q):
                    yield k,l,p,s

def higher():
    # X=1, Y=2. Old result 0, new result a table on two round trips.
    r = [(0,0),(0,1)]
    for g in maps(4,2):
        def agrees(c):
            k,l,p,s = c
            return g[2*s[l[0]]+s[l[1]]] == 0
        if not all(agrees(c) for t in range(4) for c in
                   callbacks(1,2,t,t,r,[(i,i) for i in range(t)])):
            continue
        for t,u in product(range(4), repeat=2):
            for q in rels(t,u):
                for c in callbacks(1,2,t,u,r,q):
                    if not agrees(c):
                        print("higher: g, T, U, Q, callbacks",g,t,u,q,c)
                        return
    raise AssertionError("missing higher-order witness")

def simple():
    # f : (X,T,T) → (X,T), branching on X, choosing either T.
    # Every table is uniform in T. Check the diagonal first, then arbitrary Q.
    count = passed = 0
    for x,y in product((1,2),repeat=2):
        for r in rels(x,y):
            for f,g in product(maps(x,2*x),maps(y,2*y)):
                if not all((f[a]//2,g[b]//2) in r and f[a]%2 == g[b]%2 for a,b in r):
                    continue
                passed += 1
                for t,u in product(range(4),repeat=2):
                    for q in rels(t,u):
                        for (a,b),ij,kl in product(r,q,q):
                            count += 1
                            assert (f[a]//2,g[b]//2) in r
                            assert ((ij,kl)[f[a]%2][0],(ij,kl)[g[b]%2][1]) in q
    print("simple: diagonal passes, related inputs",passed,count)

def composition():
    # (X→Bit)→Bit. Propagate Boolean truth tables through two arrows.
    def arrow(r,x,y):
        return [(i,j) for i,f in enumerate(maps(x,2)) for j,g in enumerate(maps(y,2))
                if all(f[a]==g[b] for a,b in r)]
    def twice(r,x,y):
        return arrow(arrow(r,x,y),2**x,2**y)
    for x,y,z in product([1,2],repeat=3):
        for r,q in product(rels(x,y),rels(y,z)):
            end = twice([(a,c) for a,b in r for d,c in q if b==d],x,z)
            for (f,g),(h,k) in product(twice(r,x,y),twice(q,y,z)):
                if g==h and (f,k) not in end:
                    print("composition: sizes, relations, tables",x,y,z,r,q,f,g,k)
                    return
    raise AssertionError("missing composition witness")

if __name__ == "__main__":
    higher()
    composition()
    simple()
