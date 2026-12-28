"""Classify finite probes before proving the unbounded statement."""
from itertools import product
from collections import defaultdict

words=[w for n in range(6) for w in product((0,1),repeat=n)]
def counts(w):
    return (len(w),sum(w))
def plug(x,y):
    return tuple(i*j for i in x for j in y)
def test(before,mask,w):
    return all(not m or k==j for m,k,j in zip(mask,counts(before),counts(w)))
def sig(before,mask):
    return tuple(test(before,mask,w) for w in words)
profiles=defaultdict(list)
for b in [(),(0,),(1,)]:
    for m in product((0,1),repeat=2):
        profiles[sig(b,m)].append((b,m))
assert len(profiles)==7
print('all probes',len(profiles))
for p in profiles.values():
    print(p)
for closed in [False,True]:
    restricted={sig(b,tuple(int(strict or (closed and i==0)) for i in counts(b)))
                for b in [(),(0,),(1,)] for strict in [False,True]}
    assert len(restricted)==(5 if closed else 4)
    print('track zero even if unrestricted',closed,len(restricted))

# Forgetting whether a hidden parameter is actually consumed fails.
for w in [(0,),()]:
    print('runtime',sum(w),'two clients consuming one token',len(plug((1,1),w)))
