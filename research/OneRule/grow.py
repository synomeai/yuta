"""Interfaces that only grow, {A} ⊆ {A,B} ⊆ {A,B}: three versions with two states,
all relations, moves and predicates. After any use, moving changes no answer.
Control: the middle version loses B (the shape of Route)."""
import random, itertools
S=(0,1); ops=[tuple(x) for x in itertools.product(itertools.product(S,S),repeat=2)]  # state -> (state,out)
rels=[frozenset(r) for k in range(5) for r in itertools.combinations([(a,b) for a in S for b in S],k)]
moves=list(itertools.product(S,repeat=2)); preds=[frozenset(),frozenset({0}),frozenset({1}),frozenset({0,1})]
def exchanges(v,w,shared):
    vm,vp=v; wm,wp=w
    for r in rels:
        if (0,0) not in r or not all(a in vp and b in wp for a,b in r): continue
        if not all((vm[o][a][0],wm[o][b][0]) in r and vm[o][a][1]==wm[o][b][1] for o in shared for a,b in r): continue
        for m in moves:
            if all((s,m[s]) in r for s in vp): yield m
def differ(v,w,a,b,shared):
    seen={(a,b)}; todo=[(a,b)]
    while todo:
        a,b=todo.pop()
        for o in shared:
            (c,x),(d,y)=v[0][o][a],w[0][o][b]
            if x!=y: return True
            if (c,d) not in seen: seen.add((c,d)); todo.append((c,d))
    return False
def reach(v,start,names):
    seen=set(start); todo=list(seen)
    while todo:
        s=todo.pop()
        for o in names:
            t=v[0][o][s][0]
            if t not in seen: seen.add(t); todo.append(t)
    return seen
def run(sets,seed,n):
    # sets: names of each version; answers after the last move are compared with the version before it, and with the first over its own names
    R=random.Random(seed); chains=bad=0
    for _ in range(n):
        vs=[({o:R.choice(ops) for o in names},R.choice(preds)) for names in sets]
        def go(i,states):   # states: pairs (state of the first version that never moved or None, state now)
            nonlocal chains,bad
            if i+1==len(vs): return
            shared=sets[i]&sets[i+1]
            for m in set(exchanges(vs[i],vs[i+1],shared)):
                if i+2==len(vs): chains+=1
                for a,s in states:
                    if differ(vs[i],vs[i+1],s,m[s],shared) or a is not None and differ(vs[0],vs[i+1],a,m[s],sets[0]&sets[i+1]): bad+=1; return
                nxt={(a,m[s]) for a,s in states}
                # go on with shared names of the first (both sides), then with any of this version (the first side is lost)
                pairs=set(nxt); todo=list(pairs)
                while todo:
                    a,s=todo.pop()
                    for o in sets[i+1]:
                        b=vs[0][0][o][a][0] if a is not None and o in sets[0] else None
                        q=(b,vs[i+1][0][o][s][0])
                        if q not in pairs: pairs.add(q); todo.append(q)
                go(i+1,pairs)
        go(0,{(s,s) for s in reach(vs[0],{0},sets[0])})
    return chains,bad
A,AB=frozenset("A"),frozenset("AB")
print("grow, grow   chains %d, wrong %d"%run([A,AB,AB],1,500000))
print("same x3      chains %d, wrong %d"%run([AB,AB,AB],2,500000))
print("lost, back   chains %d, wrong %d"%run([AB,A,AB],3,500000))
