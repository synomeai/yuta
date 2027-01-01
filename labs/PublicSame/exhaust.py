"""Independent search over both input letters, both outputs and start state 0."""
from collections import Counter, deque
from itertools import product
from pathlib import Path
from subprocess import check_output

def states(m):
    return range(len(m[0]))

def successors(m,n,p):
    return zip(m[1][p[0]],n[1][p[1]])

def distinguish(m,n,start=(0,0)):
    queue=deque([(start,'')])
    seen={start}
    while queue:
        p,w=queue.popleft()
        if m[0][p[0]] != n[0][p[1]]:
            return w
        for a,q in zip('LH',successors(m,n,p)):
            if q not in seen:
                seen.add(q)
                queue.append((q,w+a))
    return None

def stable(m,n,r):
    return all(m[0][x]==n[0][y] and all(q in r for q in successors(m,n,(x,y)))
               for x,y in r)

def valid(m,n,move,r):
    return (0,0) in r and all(p in r for p in enumerate(move)) and stable(m,n,r)

def tables():
    for size in (1,2):
        for out in product('LH',repeat=size):
            for rows in product(list(product(range(size),repeat=2)),repeat=size):
                yield ''.join(out),rows

def test(m,n,c):
    pairs=list(product(states(m),states(n)))
    words={p:distinguish(m,n,p) for p in pairs}
    agree={p for p in pairs if words[p] is None}
    union=set()
    good=set()
    moves=list(product(states(n),repeat=len(m[0])))
    for mask in product((False,True),repeat=len(pairs)):
        r={p for p,b in zip(pairs,mask) if b}
        if stable(m,n,r):
            union.update(r)
        for f in moves:
            c['candidates']+=1
            if valid(m,n,f,r):
                good.add(f)
    assert union==agree
    assert good=={f for f in moves if (0,0) in agree and set(enumerate(f))<=agree}
    c['pairs']+=1
    c['start']+=(0,0) in agree
    c['migration']+=bool(good)
    c['start_only']+=((0,0) in agree and not good)
    c['one_way']+=bool(good) and not all(any((x,y) in agree for x in states(m)) for y in states(n))
    c['delayed']+=words[0,0] not in (None,'')
    c['max_depth']=max(c['max_depth'],len(words[0,0] or ''))

    return ''.join('1' if b else '0' for b in
                   [(0,0) in agree, bool(good)] + [p in agree for p in pairs])

if __name__=='__main__':
    counts=Counter()
    path=Path(__file__).resolve()
    rows=check_output(['lake','env','lean','--run',str(path.parents[2]/'Tests/PublicSame_Scan.lean')],
                      cwd=path.parents[2],text=True).splitlines()
    assert len(rows)==4356
    for row,(m,n) in zip(rows,product(tables(),repeat=2)):
        expected=test(m,n,counts)
        assert row==expected,(m,n,row,expected)
    assert counts['pairs']==len(rows)
    print(dict(counts))
