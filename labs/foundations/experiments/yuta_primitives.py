"""Finite independent oracles for YutaPrimitives.lean. Python 3.10+, no dependencies."""
from itertools import product, combinations
from collections import Counter, deque
assert __debug__
D=((0,0),(1,0),(1,1),(2,0),(2,1),(2,2))
grants=('index','erase','linear','ghost','reuse','mixed')
def probes(d):
    l,r=d
    return (l==0,(l,r)==(1,0),(l,r)==(1,1),r==0,True,r==1)
def add(a,b): return tuple(min(x+y,2) for x,y in zip(a,b))
def mul(a,b): return tuple(min(x*y,2) for x,y in zip(a,b))
def minimal_tests(rows):
    rows=set(rows)
    for n in range(len(next(iter(rows)))+1):
        sols=[cols for cols in combinations(range(len(next(iter(rows)))),n)
              if len({tuple(r[i] for i in cols) for r in rows})==len(rows)]
        if sols: return sols

def grade_contexts():
    # Pointwise closure gives ALL unary polynomial functions, even if the
    # variable is used multiple times. Saturation concerns functions, not syntax.
    fs={D}|{(d,)*len(D) for d in D}
    while True:
        more={tuple(op(a,b) for a,b in zip(f,g)) for f,g in product(fs,repeat=2)
              for op in (add,mul)}
        if more<=fs: break
        fs|=more
    base=[probes(x) for x in D]
    assert len(set(base))==6
    assert len({p[:-1] for p in base})==5
    assert all(probes(f[4])[:-1]==probes(f[5])[:-1] for f in fs)
    assert all((x[0],x[1]!=0)==(y[0],y[1]!=0)
               for x,y in product(D,repeat=2) if probes(x)[:-1]==probes(y)[:-1])
    print('Signatures',grants)
    for d,p in zip(D,base): print(d,''.join(str(int(x)) for x in p))
    print('Grant identification, minimum tests by demand index:',minimal_tests(zip(*base)))
    print('Demand profiles, minimum direct grant tests:',minimal_tests(base))
    print('Unary polynomial functions:',len(fs))
    keys={tuple(probes(f[i])[j] for i in range(6)) for f in fs for j in range(len(grants))}
    assert len(set(zip(*keys)))==6
    coarse={tuple(probes(f[i])[j] for i in range(6)) for f in fs for j in range(len(grants)-1)}
    assert len(set(zip(*coarse)))==5
    probes3=[(probes(d)[0],probes(d)[3],probes(mul(d,(1,0)))[1]) for d in D]
    assert len(set(probes3))==5 and len(minimal_tests(zip(*coarse))[0])==3
    assert len(fs)==19 and len(coarse)==7
    print('Distinct Boolean contextual tests:',len(keys),'minimum number:',len(minimal_tests(zip(*keys))[0]))
    # Is agreement under a chosen observer set itself a congruence?
    counts=Counter()
    for mask in range(1 << len(grants)):
        def sig(d): return tuple(x for i,x in enumerate(probes(d)) if mask>>i&1)
        direct=len({sig(d) for d in D})
        deep=len({tuple(sig(f[i]) for f in fs) for i in range(6)})
        counts[direct,deep]+=1
    print('direct vs contextual classes by probe subset',sorted(counts.items()))

def positive():
    # Classify all unary predicates on three objects under each 3x3 test table.
    # Check that arbitrary conjunctions give exactly the double closure fixed points.
    masks=range(8)
    counts=Counter()
    for table in product(masks,repeat=3):
        defs={7}
        for col in table:
            defs|={a&col for a in defs}
        def close(a):
            val=7
            for col in table:
                if a&~col==0: val &= col
            return val
        for goal in masks:
            c=close(goal)
            assert goal&~c==0 and close(c)==c and ((c==goal)==(goal in defs))
            assert (goal in defs)==all(any(goal&~col==0 and not(col>>x&1)
                for col in table) for x in range(3) if not(goal>>x&1))
        counts[len(defs)]+=1
    print('512 test tables x 8 goals. #definable:',sorted(counts.items()))

def machine():
    # 3 states x 2 events, fixed initial state 0, binary observation.
    # Compare right-language states and two-sided fragments by two independent routes.
    states=range(3)
    root=tuple(states)
    checked=0
    hist=Counter()
    for flat in product(states,repeat=6):
        gen=(flat[:3],flat[3:])
        def cat(f,g): return tuple(g[x] for x in f)
        mon={root}
        while True:
            step={cat(f,g) for f in mon for g in gen}
            if step<=mon: break
            mon |=step
        reachable={f[0] for f in mon}
        if len(reachable)<3: continue
        for out in product(range(2),repeat=3):
            # Minimise by iterative refinement.
            codes=out
            while True:
                sig=[(codes[i],*(codes[g[i]] for g in gen)) for i in states]
                ids={v:k for k,v in enumerate(dict.fromkeys(sig))}
                other=tuple(ids[x] for x in sig)
                if codes==other: break
                codes=other
            # Independent two-sided tests, all prefixes and suffixes via closure.
            right={i:tuple(out[g[i]] for g in mon) for i in states}
            assert all((right[i]==right[j])==(codes[i]==codes[j]) for i,j in product(states,repeat=2))
            # Every left context reaches one of these three states.
            mapping={}
            for f in mon:
                two=tuple(right[f[i]] for i in states)
                action=tuple(codes[f[i]] for i in states)
                assert mapping.setdefault(two,action)==action
            assert len(mapping)==len(set(mapping.values()))
            hist[len(set(codes)),len(mapping)]+=1
            checked+=1
    print('Reachable labeled machines:',checked,'state vs fragment classes:',sorted(hist.items()))
    assert max(b for a,b in hist if a==3)>3

def tickets():
    # Equal successful output words. Two possible costs, both additive.
    def run(n,rate): return ('ok',)*n, n*rate
    def cumulative(n,unit_cost): return n*unit_cost
    for n in range(9):
        assert run(n,1)[0]==run(n,2)[0]
        for m in range(9):
            for c in (1,2):
                assert cumulative(n+m,c)==cumulative(n,c)+cumulative(m,c)
    assert cumulative(2,2)>2 and cumulative(2,1)<=2
    # Two possible monoidal products on a discrete category with the same arrows.
    ops=[lambda a,b:a^b,lambda a,b:a|b]
    for op in ops:
        assert all(op(0,x)==x and op(x,y)==op(y,x) and op(op(x,y),z)==op(x,op(y,z))
                   for x,y,z in product(range(2),repeat=3))
    assert ops[0](1,1)!=ops[1](1,1)

def store():
    # All two-state total machines over OK / refusal. Observation is one bit.
    # Initial state 0. Spec: flip on OK and preserve on refusal. For two states
    # both must be reachable, so also enumerate 3-state machines to expose junk.
    for n in (2,3):
        counts=Counter()
        for steps in product(range(n),repeat=n*2):
            reached={0}
            while True:
                more={steps[2*i+a] for i in reached for a in (0,1)}
                if more<=reached: break
                reached |=more
            for out in product((0,1),repeat=n):
                if out[0]: continue
                def good(i):
                    return all(out[steps[2*i+a]]==out[i]^a for a in (0,1))
                weak=all(map(good,reached))
                strong=all(map(good,range(n)))
                # Whole observation from 0 checked separately by synchronized BFS.
                seen=set()
                q=deque([(0,0)])
                bad=False
                while q:
                    i,b=q.popleft()
                    if (i,b) in seen: continue
                    seen.add((i,b))
                    if out[i]!=b:
                        bad=True
                        break
                    for a in (0,1): q.append((steps[2*i+a],b^a))
                assert weak==(not bad)
                counts[weak,strong]+=1
        assert not counts[False,True]
        if n==3: assert counts[True,False]>0
        print('Toy store, states, (reachable,all):',n,sorted(counts.items()))

if __name__=='__main__':
    grade_contexts()
    positive()
    machine()
    tickets()
    store()
    print('PASS')
