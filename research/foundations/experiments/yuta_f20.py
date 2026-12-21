"""F20. Python 3.10+, no packages. Run without -O."""
from functools import cache
from itertools import product, permutations
assert __debug__
bits=(0,1)
worlds=tuple(product(bits,repeat=3))
qs=range(3)
W=range(8)
def run(p,w):
    log=[]
    while type(p) is tuple:
        q,x,y=p
        r=worlds[w][q]
        log.append((q,r))
        p=(x,y)[r]
    return tuple(log),p

@cache
def plans(n):
    if not n: return bits
    return bits+tuple(product(qs,plans(n-1),plans(n-1)))

def table(p):
    return tuple(run(p,w)[1] for w in W)

def graph(t):
    return sum(1<<(2*w+a) for w,a in enumerate(t))

def synth(n,goal,S=tuple(W)):
    for a in bits:
        if all(goal & (1<<(2*w+a)) for w in S): return a
    if n:
        for q in qs:
            ks=[synth(n-1,goal,tuple(w for w in S if worlds[w][q]==r)) for r in bits]
            if None not in ks: return (q,*ks)
    return None

# Independent oracle: enumerate all trees and every relational supergraph.
def up(tables):
    goals=set()
    for t in tables:
        g=graph(t)
        for extra in product(bits,repeat=8):
            goals.add(g | sum(x<<(2*w+1-t[w]) for w,x in enumerate(extra)))
    return goals

T=[]
for n in range(3):
    ts=set(map(table,plans(n)))
    T.append(ts)
    goals=up(ts)
    print('depth, trees, behaviours, relational goals',n,len(plans(n)),len(ts),len(goals))
    for g in range(1<<16):
        p=synth(n,g)
        assert (p is not None)==(g in goals)
        if p is not None:
            assert all(len(run(p,w)[0])<=n for w in W)
            assert graph(table(p)) & ~g == 0

fixed={tuple(out[2*x[i]+x[j]] for x in worlds)
       for i,j in product(qs,repeat=2) for out in product(bits,repeat=4)}
mux=tuple(x[1+x[0]] for x in worlds)
assert mux in T[2]-fixed
assert all(tuple(x[i] for x in worlds) in T[1] for i in qs)
assert T[1] < fixed < T[2]
assert all({t[w] for t in T[0]}=={t[w] for t in T[2]}==set(bits) for w in W)
print('fixed behaviours, goals',len(fixed),len(up(fixed)))
print('adaptive only',len(T[2]-fixed),'mux',synth(2,graph(mux)))
# Replacing an answer-only equivalent implementation breaks a query budget.
assert table(0)==table((0,0,0)) and run(0,0)!=run((0,0,0),0)

# Two stages write inverse permutations of four states. Compatibility under a
# hidden shared choice of k, with the minimal number of independent blocks.
P=list(permutations(range(4)))
S={(p,q) for p,q in product(P,repeat=2) if all(q[p[i]]==i for i in range(4))}
assert len(S)==24
assert all((p,v) not in S for (p,q),(u,v) in permutations(S,2))
print('inverse pairs: blocks, minimum fixed-length bits',len(S),(len(S)-1).bit_length())

# F19 timeout. State (committed,dedup,status). "inspect" consumes a call.
profiles=list(product(bits,repeat=2))
def ok(c,d,s,a,b):
    if a=='finish': return bool(c)
    if a=='retry': return b>=2 and (not c or d)
    if a=='inspect': return s and 2+(1-c)<=b
    return False
def choices(P,b):
    return {a for a in ('finish','retry','inspect','wait')
            if all(ok(c,d,s,a,b) for d,s in P for c in bits)}
L,R=profiles[1:3]
assert choices([L],3)=={'inspect'} and choices([R],3)=={'retry'}
assert not choices([L,R],3)
assert not choices([L],2) and choices([R],2)=={'retry'}
print('deployment bit required at b=3, insufficient at b=2')
# Jointly solve two goals with one shared implementation, versus mixing witnesses.
A=graph((0,)*8)
B=graph((1,)*8)
assert synth(0,A) is not None and synth(0,B) is not None and synth(0,A&B) is None
print('PASS')
