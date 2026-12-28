"""Python 3.10+; use assertions. Finite deterministic total Moore machines."""
from collections import Counter, deque
from itertools import product
from typing import NamedTuple

class Machine(NamedTuple):
    out: tuple
    nxt: tuple  # rows in order, event 0 = fail, 1 = pass. Start at 0.

def reach(a,b):
    # Shortest representative history per reachable pair.
    history={(0,0):''}
    q=deque(history)
    while q:
        i,j=q.popleft()
        for e in range(2):
            p=a.nxt[i][e],b.nxt[j][e]
            if p not in history:
                history[p]=history[i,j]+'FS'[e]
                q.append(p)
    return history

def distinguish(b,u,v):
    q=deque([(u,v,'')])
    seen=set()
    while q:
        i,j,t=q.popleft()
        if (i,j) in seen: continue
        seen.add((i,j))
        if b.out[i]!=b.out[j]: return t
        for e in range(2):
            q.append((b.nxt[i][e],b.nxt[j][e],t+'FS'[e]))
    return None

def classes(b):
    parts=b.out
    while True:
        keys=[(parts[i],parts[x],parts[y]) for i,(x,y) in enumerate(b.nxt)]
        ids={k:i for i,k in enumerate(dict.fromkeys(keys))}
        refined=tuple(ids[k] for k in keys)
        if refined==parts: return parts
        parts=refined

def boundary(a,b):
    # Old *stored state*, independent of whether all its bits are publicly visible.
    histories=reach(a,b)
    labels=classes(b)
    now,forever={},{}
    for i,j in histories:
        now.setdefault(i,set()).add(b.out[j])
        forever.setdefault(i,set()).add(labels[j])
    return max(map(len,now.values())),max(map(len,forever.values()))

def oracle(a,b):
    pairs=reach(a,b)
    # Try every translation of old states to concrete target states. Compare
    # equality of immediate responses and all future responses independently.
    immediate=lasting=False
    for m in product(range(len(b.out)),repeat=len(a.out)):
        if all(b.out[m[i]]==b.out[j] for i,j in pairs):
            immediate=True
            if all(distinguish(b,m[i],j) is None for i,j in pairs):
                lasting=True
                break
    return immediate,lasting

def main():
    machines=[Machine(out,(t[:2],t[2:])) for out in product(range(2),repeat=2)
              for t in product(range(2),repeat=4)]
    counts=Counter()
    for a,b in product(machines,repeat=2):
        i,j=boundary(a,b)
        assert (i==1,j==1)==oracle(a,b)
        counts[i,j]+=1
    print('binary pairs (current labels, continuing labels):',sorted(counts.items()))
    old=Machine((0,1),((1,1),(0,0)))
    triples=Counter()
    for t in product(range(3), repeat=6):
        for out in product(range(2), repeat=3):
            b=Machine(out,(t[:2],t[2:4],t[4:]))
            i,j=boundary(old,b)
            assert (i==1,j==1)==oracle(old,b)
            triples[i,j]+=1
    print('fixed parity to 3-state targets:',sorted(triples.items()))
    new=Machine((0,0,1),((1,0),(1,2),(1,0)))
    assert boundary(old,new)==(2,3)
    print('reachable (parity,status) and shortest witnesses:',reach(old,new))
    for i,j in ((0,1),(0,2),(1,2)):
        print('status pair, distinguishing suffix:',i,j,repr(distinguish(new,i,j)))
    # Compare all binary state updates paired with the old parity bit.
    # Without loss of generality the initial auxiliary bit is 0.
    n=0
    for rec in product(range(2),repeat=8):
        a=Machine((0,0,1,1), tuple(tuple(2*(1-i//2)+rec[2*i+e]
                                           for e in range(2)) for i in range(4)))
        n+=boundary(a,new)[0]==1
    assert n==0
    print('one-bit extensions supporting the observation:',n,'/ 256')
    # Old parity alone and old parity plus status have identical public
    # output streams. Only the latter can migrate to the recovery monitor.
    enlarged=Machine((0,0,0,1,1,1),tuple(
        tuple(3*(1-i//3)+new.nxt[i%3][e] for e in range(2)) for i in range(6)))
    assert all(old.out[i]==enlarged.out[j] for i,j in reach(old,enlarged))
    assert oracle(old,new)==(False,False) and oracle(enlarged,new)==(True,True)
    print('public traces equal; upgrade possible only with status')
    print('PASS')
if __name__=='__main__':
    main()
