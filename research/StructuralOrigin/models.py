"""Countermodels before strengthening. eq compares client counts n and m."""
from itertools import product

def partitions(n):
    if n==1:
        yield (0,)
    else:
        for p in partitions(n-1):
            for x in range(max(p)+2):
                yield p+(x,)

def classify(n):
    allp=list(partitions(n))
    counts={}
    for p in allp:
        shift=all(p[x]!=p[y] or p[x+1]==p[y+1] for x,y in product(range(n-1),repeat=2))
        cancel=all(p[x+1]!=p[y+1] or p[x]==p[y] for x,y in product(range(n-1),repeat=2))
        convex=all(p[i]!=p[k] or p[i]==p[j] for i in range(n) for j in range(i,n) for k in range(j,n))
        retract=all(p[x]!=p[y] or p[max(0,x-1)]==p[max(0,y-1)]
                    for x,y in product(range(n),repeat=2))
        assert (shift and retract)==(shift and cancel and convex)
        if shift:
            for a in range(n):
                period=next((i-a for i in range(a+1,n) if p[i]==p[a]),n)
                assert all((p[i]==p[a])==((i-a)%period==0) for i in range(a,n))
            hide=all(p[1]!=p[k] or p[1]!=p[j] or p[1]==p[j-1]
                     for k in range(2,n) for j in range(1,k+1))
            assert hide==(p[1]==p[0] or p[1] not in p[2:])
        counts.setdefault((shift,cancel,convex),[]).append(p)
    print(n,len(allp),[len(counts.get(t,[])) for t in [(1,1,1),(0,1,1),(1,0,1),(1,1,0)]])
    assert set(counts[True,True,True])=={tuple(range(n)),(0,)*n}
    assert all(counts[t] for t in [(0,1,1),(1,0,1),(1,1,0)])
    if n==6:
        print('omit extension, cancellation, convexity',*[counts[t][0] for t in [(0,1,1),(1,0,1),(1,1,0)]])
for n in range(3,9):
    classify(n)
