"""Python 3.10+. Exact small-instance oracles and a synthetic impact index."""
from itertools import product, combinations
from collections import Counter, deque, defaultdict
from functools import cache
import argparse
assert __debug__, "run with assertions enabled"

def fits(d,w,r):
    return (d|w) & ~r == 0

def min_cover(edges):
    """Smallest cover by safe Cartesian products. Returns witness rectangles."""
    E=set(edges)
    left=sorted({x for x,_ in E})
    right={y for _,y in E}
    candidates=set()
    # Completing each nonempty left set on both sides never adds a bad edge.
    for i in range(1,1<<len(left)):
        L=[x for j,x in enumerate(left) if i>>j&1]
        R={y for y in right if all((x,y) in E for x in L)}
        if R:
            L=[x for x in left if all((x,y) in E for y in R)]
            candidates.add(frozenset(product(L,R)))
    @cache
    def solve(todo):
        if not todo: return ()
        e=min(todo,key=lambda e:sum(e in c for c in candidates))
        return min(((c,)+solve(todo-c) for c in candidates if e in c),key=len)
    answer=solve(frozenset(E))
    assert set().union(*answer)==E
    return answer

def storage(n):
    masks=range(1<<n)
    counts=[]
    for d in masks:
        E={(w,r) for w,r in product(masks,repeat=2) if fits(d,w,r)}
        C=min_cover(E)
        assert len(C)==1<<(n-d.bit_count())
        counts.append(len(C))
        for w,v in product(masks,repeat=2):
            assert all(not fits(d,w,r) or fits(d,v,r) for r in masks)==fits(d,v,d|w)
        for p in range(1,1<<len(masks)):
            W=[w for w in masks if p>>w&1]
            need=d
            for w in W: need|=w
            assert all(all(fits(d,w,r) for w in W)==fits(need,0,r) for r in masks)
    print('n, covers by D, residual checks',n,counts,len(masks)**2*((1<<len(masks))-1))

def rectangles3():
    # Independent breadth-first oracle, includes every non-maximal rectangle.
    edges=list(product(range(3),repeat=2))
    rect={sum(1<<i for i,(x,y) in enumerate(edges) if l>>x&1 and r>>y&1)
          for l,r in product(range(1,8),repeat=2)}
    dist={0:0}
    q=deque([0])
    while q:
        p=q.popleft()
        for c in rect:
            if p|c not in dist:
                dist[p|c]=dist[p]+1
                q.append(p|c)
    assert len(dist)==512
    for p in range(512):
        assert len(min_cover([e for i,e in enumerate(edges) if p>>i&1]))==dist[p]
    gap={(0,0),(1,1),(2,0),(2,1)}
    assert len(min_cover(gap))==2
    assert len({tuple(y for y in range(2) if (x,y) in gap) for x in range(3)})==3
    print('3x3 relations by optimum',sorted(Counter(dist.values()).items()))

def delta():
    cases=lost=0
    for a,r,b,s in product(range(8),repeat=4):
        if a&~r: continue
        broken=(b&~a&~s)|(r&~s&b)
        assert broken==b&~s
        cases+=1
        lost+=bool(broken)
    print('valid baselines x updates, broken',cases,lost)

def project(x,cols):
    return tuple(x[i] for i in cols)

def factor(domain,allowed):
    """Minimum number of unary/binary projected predicates, or one full check."""
    cols=range(len(domain[0]))
    scopes=[c for n in (1,2) for c in combinations(cols,n)]
    tests={c:{project(x,c) for x in allowed} for c in scopes}
    rejected={c:{x for x in domain if project(x,c) not in tests[c]} for c in scopes}
    bad=set(domain)-allowed
    for n in range(len(scopes)+1):
        for subset in combinations(scopes,n):
            if set().union(*(rejected[c] for c in subset))==bad:
                return subset, None
    return (tuple(cols),),min(bad-set().union(*rejected.values()))

def split():
    xyz=list(product(range(2),repeat=3))
    h=Counter()
    cuts=Counter()
    for p in range(256):
        S={x for i,x in enumerate(xyz) if p>>i&1}
        cols,example=factor(xyz,S)
        accepted={x for x in xyz if all(any(project(x,c)==project(y,c) for y in S) for c in cols)}
        assert accepted==S
        if example is not None:
            # Partition (writer,migrator) by the set of compatible readers.
            tag={(w,m): tuple(r for r in range(2) if (w,m,r) in S)
                 for w,m in product(range(2),repeat=2)}
            assert {x for x in xyz if x[2] in tag[x[:2]]}==S
            cuts[len(set(tag.values()))]+=1
        h['ternary' if example is not None else len(cols)]+=1
    print('irreducible triples by deterministic summaries',sorted(cuts.items()))
    parity={x for x in xyz if x[0]^x[1]==x[2]}
    print('binary cubes by factor count',h,'parity obstruction',factor(xyz,parity))
    assert factor(xyz,parity)[1]==(0,0,1)
    dom=list(product(range(8),repeat=3))
    S={x for x in dom if fits(*x)}
    assert factor(dom,S)==(((0,2),(1,2)),None)
    print('storage D,W,R triples, valid, factors',len(dom),len(S),factor(dom,S)[0])

def migration(bug=None):
    # State: durable (tag,payload), pending new payload, last acknowledged value.
    q=deque([(((0,a),None,a),()) for a in range(2)])
    seen=set()
    while q:
        z,path=q.popleft()
        if z in seen: continue
        seen.add(z)
        (f,b),tmp,a=z
        val=b^f
        if bug=='wrong decoder' and f: val=b
        if val!=a: return path+('read',)
        for op in ('prepare','publish','crash','write0','write1'):
            live,t,v=z
            if op=='prepare': t=val^1
            elif op=='publish' and tmp is not None: live,t=(1,tmp),None
            elif op=='crash':
                if bug=='torn' and t is not None: live=(1,b)
                t=None
            elif op.startswith('write'):
                v=int(op[-1])
                live=(1,v^1)
                if bug!='stale': t=None
            q.append(((live,t,v),path+(op,)))
    return len(seen)

def impact():
    # Deterministic workload. Each consumer requires two distinct formats.
    index=defaultdict(set)
    records=[]
    for i in range(100000):
        a=i%100
        b=(a+1+i//100%99)%100
        need=1<<a|1<<b
        r=need|1<<((a+13)%100)
        records.append((need,r))
        index[a].add(i)
        index[b].add(i)
    removed=17
    broken={i for i,(need,r) in enumerate(records) if need & ~(r & ~(1<<removed))}
    assert broken==index[removed]
    print('records, exact failures after removal of format 17',len(records),len(broken))

def reach(seeds,edges):
    adj=defaultdict(list)
    for a,b in edges: adj[a].append(b)
    visited=set(seeds)
    q=deque(visited)
    while q:
        for y in adj[q.popleft()]:
            if y not in visited:
                visited.add(y)
                q.append(y)
    return visited

def incremental(old,a,b,e,f):
    # Mark edits and all downstream nodes. Rebuild only that region.
    affected=reach((a^b)|{v for _,v in e^f},f)
    rebuilt=reach((old-affected)|(b&affected),{(u,v) for u,v in f if v in affected})
    return rebuilt,affected

def flow():
    nodes=range(3)
    pairs=list(product(nodes,repeat=2))
    roots=[{v for v in nodes if m>>v&1} for m in range(8)]
    count=0
    for mask in range(512):
        e={p for i,p in enumerate(pairs) if mask>>i&1}
        for a in roots:
            old=reach(a,e)
            for b,f in [(b,e) for b in roots]+[(a,e^{p}) for p in pairs]:
                got,region=incremental(old,a,b,e,f)
                assert got==reach(b,f) and (old^got)<=region
                count+=1
    e={(0,1),(1,2),(2,1)}
    old=reach({0},e)
    # Reusing old facts in a loop keeps a phantom dependency after removal.
    naive={v for u,v in e if u in old}
    assert naive=={1,2}=={v for u,v in e if u in naive}
    assert incremental(old,{0},set(),e,e)[0]==set()
    # A backup still feeds the old format even after production cutover.
    f={(0,2),(1,2),(2,3),(3,2)}
    old=reach({0,1},f)
    new,area=incremental(old,{0,1},{1},f,f)
    assert area=={0,2,3} and old-new=={0} and 3 in new
    print('graph edits, backup candidate region, changed',count,sorted(area),sorted(old-new))

def semantics():
    # New-tag payload is complemented. All 16 total bit decoders support
    # both tags syntactically; success depends on the values they return.
    cs=list(product(range(2),repeat=4))
    def valid(d,tags):
        return all(d[2*t+(v^t)]==v for t in tags for v in (0,1))
    assert sum(valid(d,[1]) for d in cs)==4
    assert sum(valid(d,[0,1]) for d in cs)==1
    print('16 decoders: new-only 4, both 1')
    # A common tag for each producer is too strong for a mixed producer.
    assert fits(1,2,3) and not fits(1,2,2)
    assert fits(0,3,3) and not any((3 & ~(1<<k))==0 for k in (0,1))

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--formats',type=int,choices=(1,2,3),default=3)
    n=parser.parse_args().formats
    storage(n)
    rectangles3()
    delta()
    split()
    for bug in (None,'wrong decoder','torn','stale'):
        print('migration',bug,migration(bug))
    assert type(migration()) is int
    assert all(type(migration(b)) is tuple for b in ('wrong decoder','torn','stale'))
    assert migration('stale')==('prepare','write1','publish','read')
    flow()
    semantics()
    impact()
    print('PASS')
if __name__=='__main__': main()
