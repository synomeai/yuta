"""Exact synthesis on two three-choice teams. Python 3.10+, standard library."""
from itertools import combinations, product
from collections import Counter
from heapq import heappush, heappop

def subsets(xs):
    xs = sorted(xs)
    for k in range(1, len(xs)+1):
        yield from combinations(xs,k)

def pairs(xs):
    return set(combinations(sorted(xs),2))

def edges(r):
    return {(a,b) for a,b in pairs(r) if a[0]==b[0] or a[1]==b[1]}

def reachable(r, es):
    out = set()
    for x in r:
        seen, todo = {x}, [x]
        while todo:
            u = todo.pop()
            for a,b in es:
                if u in (a,b):
                    v = b if u == a else a
                    if v not in seen:
                        todo.append(v)
                        seen.add(v)
        out |= {(x,y) for y in seen if x < y}
    return out

def rectangles(n):
    return [frozenset(product(a,b)) for a,b in product(subsets(range(n)),repeat=2)]

def designs(r,rects):
    possible = [s for s in rects if s <= r]
    maximal = [s for s in possible if not any(s<t for t in possible)]
    goal = edges(r)
    target = reachable(r,goal)
    for d in subsets(maximal):
        if frozenset().union(*d) != r:
            continue
        edits = set().union(*(edges(s) for s in d))
        assert edits <= goal
        conn = reachable(r,edits)
        yield d,conn == target,edits == goal

def solve(r,rects):
    result = [None,None,None]
    for d,conn,direct in designs(r,rects):
        for i,ok in enumerate((True,conn,direct)):
            if ok and result[i] is None:
                result[i] = d
        if all(result):
            return tuple(map(len,result))
    raise AssertionError("Each legal local edge belongs to some rectangle")

def plan(d,start,goal,w):
    # States are (shared mode index, pair of installed choices).
    vertices = [(i,x) for i,s in enumerate(d) for x in sorted(s)]
    assert start in vertices and goal in vertices
    todo = [(0,start,[start])]
    done = set()
    while todo:
        cost,u,path = heappop(todo)
        if u in done:
            continue
        done.add(u)
        if u == goal:
            return cost,path
        for v in vertices:
            if v in done:
                continue
            if u[1] == v[1]:
                step = w
            elif u[0] == v[0] and any(x==y for x,y in zip(u[1],v[1])):
                step = 1
            else:
                continue
            heappush(todo,(cost+step,v,path+[v]))
    return None,[]

def main():
    rects = rectangles(3)
    stats = Counter(solve(frozenset(r),rects) for r in subsets(product(range(3),repeat=2)))
    assert sum(stats.values()) == 511
    print("minima (static, reachable, direct):",sorted(stats.items()))
    print("reach > static",sum(v for (a,b,c),v in stats.items() if b>a))
    print("direct > reach",sum(v for (a,b,c),v in stats.items() if c>b))
    r = frozenset((a,b) for a,b in product(range(3),repeat=2) if a!=b)
    assert solve(r,rects)==(3,5,6)
    # Independent enumeration, including the six singleton rectangles.
    raw = [s for s in rects if s <= r]
    assert len(raw) == 12
    direct = edges(r)
    best = [13,13,13]
    for cover in subsets(raw):
        if frozenset().union(*cover) != r:
            continue
        e = set().union(*(edges(s) for s in cover))
        for i,allowed in enumerate((True, reachable(r,e)==pairs(r), e==direct)):
            if allowed:
                best[i] = min(best[i],len(cover))
    assert best == [3,5,6]
    print("all 4095 covers, minimum sizes",best)
    modes = tuple(frozenset(x for x in r if x[i]==k) for i in (0,1) for k in range(3))
    # Row0 through Row2, then Col0 through Col2.
    start,goal = (0,(0,1)),(1,(1,0))
    assert plan(modes[:3],start,goal,1)[0] is None
    for w in range(11):
        best,path = plan(modes,start,goal,w)
        assert best == 3+2*w
    print("swap at w=2",plan(modes,start,goal,2))
    # Start and end in specified row modes. Find the best shared interface
    # under a reachability obligation and an explicit deployment workload.
    jobs = [((a,(a,b)),(b,(b,a))) for a,b in combinations(range(3),2)]
    costs = {}
    for design,conn,_ in designs(r,rects):
        if not conn or not set(modes[:3]) <= set(design):
            continue
        ids = [i for i,x in enumerate(modes) if x in design]
        d = tuple(modes[i] for i in ids)
        c = sum(plan(d,u,v,2)[0] for u,v in jobs)
        costs[tuple(ids)] = c
    print("sum of three swaps",costs)
    assert sorted(costs.values()) == [21,25,25,25]
    for fee in (0,1,4,5,10,20):
        print("mode fee",fee,"best (cost, modes)",min((v+fee*len(k),k) for k,v in costs.items()))

if __name__ == '__main__':
    main()
