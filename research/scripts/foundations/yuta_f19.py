"""Python 3.10+. Exhaustive finite checks, run with assertions enabled."""
from itertools import product
assert __debug__
bits = (0, 1)
worlds = list(product(bits, repeat=3))  # committed, dedup, reliable status
actions = ('finish', 'retry', 'inspect', 'wait')

def run(w, a):
    c,d,s = w
    if a == 'inspect':
        if not s: return None
        a = 'finish' if c else 'retry'
        extra = 1
    else: extra = 0
    if a == 'wait': return None
    retry = int(a == 'retry')
    return c + retry*(1-c*d), 1+retry+extra

def ok(w,a,b):
    r = run(w,a)
    return r is not None and r[0] == 1 and r[1] <= b

def synth(W,b,obs):
    keys = sorted(set(map(obs,W)))
    return [p for p in product(actions,repeat=len(keys))
            if all(ok(w,p[keys.index(obs(w))],b) for w in W)]

def masks(n):
    return [frozenset(i for i in range(n) if m>>i&1) for m in range(1<<n)]

blind = lambda w: 0
for b in (2,3):
    for d,s in product(bits,repeat=2):
        W = [(c,d,s) for c in bits]
        sol = synth(W,b,blind)
        assert sol == ([('retry',)] if d else []) + ([('inspect',)] if s and b>=3 else [])
        print('budget, dedup, status, solutions', b,d,s,sol)
    for I in masks(8)[1:]:
        W = [worlds[i] for i in I]
        # Independent check by intersecting allowed moves per observation.
        for obs in (blind,lambda w:w[0],lambda w:w[1:]):
            groups = sorted(set(map(obs,W)))
            choices = [set.intersection(*({a for a in actions if ok(w,a,b)}
                        for w in W if obs(w)==k)) for k in groups]
            assert set(synth(W,b,obs)) == set(product(*choices))
hard = [(0,0,0),(1,0,0)]
assert synth(hard,2,lambda w:w[0]) == [('retry','finish')]
assert not synth(hard,2,blind)
# Interface projection: which environments admit the same policy?
for a in actions:
    print(a, [w for w in worlds if ok(w,a,3)])
assert not any(run(w,'wait') for w in worlds)
# A lowering drops the dedup key. Source and target agree on first attempts only.
assert all(ok((c,1,0),'retry',2) for c in bits)
assert run((1,0,0),'retry') == (2,2)

# All partial demonic contracts on two states. Empty row = no obligation.
rows = masks(2)
contracts = list(product(rows,repeat=2))
def ref(p,q):
    return all(not y or (x and x<=y) for x,y in zip(p,q))
def seq(p,q):
    return tuple(frozenset().union(*(q[j] for j in x))
                 if all(q[j] for j in x) else rows[0] for x in p)
pairs = [(p,q) for p,q in product(contracts,repeat=2) if ref(p,q)]
identity = (rows[1],rows[2])
for p in contracts: assert seq(p,identity)==seq(identity,p)==p
for p,q,r in product(contracts,repeat=3):
    assert seq(seq(p,q),r)==seq(p,seq(q,r))
    if ref(p,q) and ref(q,r): assert ref(p,r)
for (p,q),(r,s) in product(pairs,repeat=2):
    assert ref(seq(p,r),seq(q,s))
print('refinements, horizontal checks',len(pairs),len(pairs)**2)
# Relational composition would silently discard branch 1.
assert seq((rows[3],rows[0]),(rows[1],rows[0]))[0]==rows[0]

# Finite dependent family Receipt(c). Distinct receipts for committed state.
F = (('pending',),('r1','r2'))
ext = [(c,t) for c in bits for t in F[c]]
maps = list(product(bits,repeat=2))
def sub(f,g): return tuple(f[i] for i in g)
for h in product(ext,repeat=2):
    sigma,t = zip(*h)
    assert tuple(zip(sigma,t))==h and all(t[i] in F[sigma[i]] for i in bits)
    for g in maps:
        assert sub(h,g)==tuple(zip(sub(sigma,g),sub(t,g)))
        for k in maps: assert sub(sub(h,g),k)==sub(h,sub(g,k))
# Static index may vary. A computation erased to timeout must factor through observation.
assert sum(len(set(t))==1 for t in product(actions,repeat=2))==4
# Two local consumers, one linear token. Static references are free.
assert [(x,y) for x,y in product(bits,repeat=2) if x+y==1]==[(0,1),(1,0)]
print('9 extensions, 36 reindexings, 144 substitutions. PASS')
# yutaos swap projected to two bits, disjoint cells, total pure transformations.
states = tuple(range(4))
swap = (0,2,1,3)
funcs = list(product(states,repeat=4))
involutions = [f for f in funcs if sub(f,f)==states]
pairs2 = [(f,g) for f,g in product(funcs,repeat=2) if sub(g,f)==states]
assert len(involutions)==10 and len(pairs2)==24
assert sum(f==swap and g==swap for f,g in pairs2)==1
assert (states,states) in pairs2 and states!=swap
assert sum(sub(g,f)==states for f in involutions for g in involutions)==10
print('swap: shared 10/256, independent 24/65536, local 1, mixed 10/100')
# Uniformity across installed environments (one common timeout observation).
for b in (2,3):
    profiles = list(product(bits,repeat=2))
    for P in masks(4)[1:]:
        W = [(c,*profiles[i]) for i in P for c in bits]
        separate = all(synth([w for w in W if w[1:]==profiles[i]],b,blind) for i in P)
        assert separate == bool(synth(W,b,lambda w:w[1:]))
        if b==3 and P=={1,2}:
            assert separate and not synth(W,b,blind)
print('30 deployment families. PASS')
