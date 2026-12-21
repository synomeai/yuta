"""Bounded strategy synthesis for Yuta B9. Python 3.9+, no packages."""
from itertools import product
from collections import deque, Counter
from functools import lru_cache
from json import dumps

# ready, waiting, fallback, done, ready-after-stall
R,W,F,D,H = range(5)
views = dict(blind=1, previous=2, command=2, waiting=2, phase=4)

def graph(table, mode, jitter):
    start = R,0,0
    todo, edges = deque([start]), {}
    while todo:
        z = todo.popleft()
        if z in edges:
            continue
        node,s,prev = z
        cmd = int(node == W)
        obs = dict(blind=0, previous=prev, command=cmd, waiting=int(node==W),
                   phase=R if node==H else node)[mode]
        ns,r = divmod(table[s*views[mode]+obs],2)
        if r and node != W:
            return None
        nxt = [[W,H] if jitter else [W],[D if r else F],[W],[R],[W]][node]
        edges[z] = [(u,ns,cmd if mode=="previous" else 0) for u in nxt]
        todo.extend(edges[z])
    return edges

def classify(table, mode, jitter):
    edges = graph(table,mode,jitter)
    if edges is None:
        return "unsafe"
    # Greatest fixed point for existence of a path avoiding done forever.
    bad = {z for z in edges if z[0]!=D}
    while True:
        new = {z for z in bad if any(w in bad for w in edges[z])}
        if new == bad:
            break
        bad = new
    # Cross-check by independent topological elimination of non-done vertices.
    nodes = {z for z in edges if z[0]!=D}
    incoming = Counter(w for z in nodes for w in edges[z] if w in nodes)
    roots = [z for z in nodes if incoming[z]==0]
    while roots:
        z = roots.pop()
        nodes.remove(z)
        for w in edges[z]:
            incoming[w] -= 1
            if w in nodes and incoming[w]==0:
                roots.append(w)
    assert bool(nodes)==bool(bad)
    return "stuck" if bad else "win"

@lru_cache(None)
def solve(mode,n,jitter):
    counts = Counter()
    best = {}
    for t in product(range(2*n), repeat=n*views[mode]):
        status = classify(t,mode,jitter)
        counts[status] += 1
        if status=="win":
            edges = graph(t,mode,jitter)
            def time(z):
                if z[0]==D:
                    return 0
                return 1+max(time(w) for w in edges[z])
            bound = max(time(z) for z in edges if z[0]==R)
            counts[bound] += 1
            best.setdefault(bound,t)
    assert sum(counts[k] for k in ("unsafe","win","stuck")) == (2*n)**(n*views[mode])
    return counts,best

def frontier(jitter):
    # Objective coordinates: channel width, current input needed, local states.
    choices = []
    for mode in views:
        for n in range(1,4 if mode=="blind" else 4 if mode=="previous" else 2):
            counts,best = solve(mode,n,jitter)
            print(jitter,mode,n,dict(counts),best)
            for bound,t in best.items():
                cost = ((views[mode]-1).bit_length(),int(mode not in ("blind","previous")),n,bound)
                choices.append((cost,mode,t))
    return [(c,m,t) for c,m,t in choices if not any(
        a!=c and all(x<=y for x,y in zip(a,c)) for a,_,_ in choices)]

# Minimal partitions for a one-way relation, including receiver side information.
def partitions(n):
    if n == 0:
        yield ()
    else:
        for p in partitions(n-1):
            for k in range(max(p,default=-1)+2):
                yield p+(k,)

def quotient(R):
    def feasible(p):
        for color in set(p):
            for column in zip(*R):
                common = set.intersection(*(allowed for i,allowed in enumerate(column)
                                            if p[i]==color))
                if not common:
                    return False
        return True
    good = [p for p in partitions(len(R)) if feasible(p)]
    def coarser(a,b):
        return all(b[i]!=b[j] or a[i]==a[j] for i in range(len(b)) for j in range(i))
    return [p for p in good if not any(q!=p and coarser(q,p) for q in good)]

if __name__=="__main__":
    for jitter in (False,True):
        f = frontier(jitter)
        print("frontier",dumps(f))
        assert {m for _,m,_ in f} == ({"command","waiting","previous"} if jitter else
                                      {"command","waiting","blind","previous"})
    for k in range(2,8):
        cuts = quotient([[set(range(k))-{i}] for i in range(k)])
        assert len(cuts)==2**(k-1)-1 and all(max(p)==1 for p in cuts)
        print("keys",k,len(cuts))
    assert solve("previous",2,True)[1]=={5:(0,2,3,0)}
    assert solve("previous",3,True)[0][4]==24
    assert solve("previous",3,True)[1][4]==(2,0,4,0,1,4)
    assert quotient([[{x&y} for y in range(2)] for x in range(2)])==[(0,1)]
    assert quotient([[{x%2,y} for y in range(2)] for x in range(4)])==[(0,0,0,0)]
