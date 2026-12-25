"""Run with Python 3.10+; no dependencies. Finite experiments, not K7."""
from itertools import product, permutations
from collections import Counter

def check(p):
    if not p:
        raise AssertionError("failed check")

# F4. Terms are variables or binary pairs. Context entries are linear.
# A hole carries a local interface. Candidate demands are inferred, not guessed.
def infer(t, ctx):
    if isinstance(t, str):
        if t not in ctx:
            raise ValueError(t)
        return ctx[t], Counter([t])
    l, r = t
    a, u = infer(l, ctx)
    b, v = infer(r, ctx)
    return (a, b), u + v

def accepts(t, ctx, target):
    try:
        ty, uses = infer(t, ctx)
        return ty == target and uses == Counter(ctx.keys())
    except ValueError:
        return False

def subst(t, env):
    if isinstance(t, str):
        return env[t]  # simultaneous, no recursive expansion of replacements
    return tuple(subst(x, env) for x in t)

def f4():
    ctx = dict(x="A", y="A", z="B")
    holes = dict(i="A", j="A", k="B")
    skeleton = ("j", ("k","i"))
    target = ("A", ("B","A"))
    check(accepts(skeleton, holes, target))
    solutions = []
    for values in product(ctx, repeat=3):
        env = dict(zip(holes, values))
        local = all(infer(env[h], ctx)[0] == ty for h,ty in holes.items())
        legal = local and Counter(values) == Counter(ctx.keys())
        check(legal == accepts(subst(skeleton, env), ctx, target))
        if legal:
            solutions.append(values)
    check(len(solutions) == 2)
    check(not accepts("x", ctx, "A"))
    check(not accepts(("i",("k","i")), holes, target))
    check(not accepts(("x",("free","y")), ctx, target))
    print("F4: 27 assignments, legal:", solutions)
    return solutions


# F5. A component provides a tuple of exports, checked jointly.
def valid_map(src, dst, env):
    if env.keys() != dst.keys():
        return False
    demand = Counter()
    for name, typ in dst.items():
        actual, uses = infer(env[name], src)
        if actual != typ:
            return False
        demand.update(uses)
    return demand == Counter(src.keys())

def f5():
    src = dict(x="A", y="A", z="A")
    mid = dict(a="A", b="A", c="A")
    dst = dict(p=("A","A"), q="A")
    client = ("q","p")
    goal = ("A", ("A","A"))
    check(accepts(client, dst, goal))
    total = staged = flat = 0
    for x,y,z in product(mid, repeat=3):
        first = dict(p=(x,y), q=z)
        for args in product(src, repeat=3):
            second = dict(zip(mid,args))
            composed = {k:subst(v,second) for k,v in first.items()}
            t = subst(subst(client,first),second)
            check(t == subst(client,composed))
            ok = valid_map(mid,dst,first) and valid_map(src,mid,second)
            final = accepts(t,src,goal)
            check(final == valid_map(src,dst,composed))
            check(not ok or final)
            total += 1
            staged += ok
            flat += final
    check((total,staged,flat)==(729,36,36))
    # A hidden interface issue: bad wiring can cancel before final checking.
    a = dict(x="A",y="B")
    b = dict(i="A",j="B")
    c = dict(m="A",n="B")
    f,g = dict(m="j",n="i"), dict(i="y",j="x")
    check(not valid_map(b,c,f) and not valid_map(a,b,g))
    check(accepts(subst(subst(("m","n"),f),g),a,("A","B")))
    print("F5: 729 wirings, 36 valid; two ill-typed swaps cancel")


# F6. A permutation maps output positions to source positions.
# Proof terms refer to primitive witnesses and a single reusable rule.
ID = (0,1,2)
PERMS = tuple(permutations(ID))
def good(p):
    return p in PERMS and all(i != j for i,j in enumerate(p))

def twice_rule(p):
    return (p, p), ("twice", ("primitive", p))

def verify(code, cert):
    match cert:
        case ("primitive", p):
            return code == (p,) and good(p)
        case ("twice", witness):
            return (len(code)==2 and code[0]==code[1]
                    and verify(code[:1], witness))
        case _:
            return False

def execute(code, xs=ID):
    for p in code:
        xs = tuple(xs[i] for i in p)
    return xs

def f6():
    # Validate the rule independently for this domain. Not true at arity 4.
    for p in PERMS:
        check(not good(p) or good(execute((p,p))))
    accepted = 0
    for p in PERMS:
        code, cert = twice_rule(p)
        check(verify(code,cert) == good(p))
        for a,b in product(PERMS, repeat=2):
            ok = verify((a,b), cert)
            check(ok == (a==b==p and good(p)))
            if ok:
                check(good(execute((a,b))))
                accepted += 1
    check(accepted == 2)
    check(not verify((ID,ID),("twice",("fake",ID))))
    q = (1,0,3,2)
    check(all(i!=j for i,j in enumerate(q)))
    check(execute((q,q),tuple(range(4))) == tuple(range(4)))
    print("F6: 216 code/certificate pairs, 2 accepted; arity 4 counterexample",q)


# F7. Forgetting a witness can be substitution. Preserving a state view
# requires checking the commuting square for each concrete transition.
def f7():
    left, right = [p for p in PERMS if good(p)]
    check(execute((left,right)) == ID)
    # Which Real(Exact left) -> Real(NoFixedPoint) maps keep the given code?
    maps = [p for p in PERMS if good(p)]
    check(len(maps)==2 and [p for p in maps if p==left]==[left])
    # Concrete state = (public bit, hidden bit), encoded as 2*public+hidden.
    states = range(4)
    view = lambda x: x // 2
    abstract = lambda b: 1-b
    valid = []
    for table in product(states, repeat=4):
        if all(view(table[s]) == abstract(view(s)) for s in states):
            valid.append(table)
    check(len(valid)==16)
    check(tuple(states) not in valid)
    # Switching at any state with identity migration preserves abstract bit
    # for both calls, even with arbitrary changes of hidden representation.
    n = 0
    for f,g,s in product(valid,valid,states):
        check(view(g[f[s]])==view(s))
        n += 1
    # A migration that flips the visible bit breaks the same client.
    flip = (2,3,0,1)
    check(flip in valid and view(flip[flip[flip[0]]]) != view(0))
    print("F7: 2 witness maps, 1 preserves code; 16/256 refine toggle;",
          n,"two-call checks; bad migration rejected")

def integrated():
    # Apply two symbolic wirings with the same substitution as F4/F5.
    ctx = dict(x="A", y="A", z="A")
    names = tuple(ctx)
    base = ("x",("y","z"))
    for p,q in product(PERMS,repeat=2):
        term = base
        for r in (p,q):
            env = dict(zip(names,(names[i] for i in r)))
            check(valid_map(ctx,ctx,env))
            term = subst(term,env)
        check(accepts(term,ctx,("A",("A","A"))))
        a,(b,c) = term
        # Substitution rewrites leaves, hence reversed execution order.
        check((a,b,c)==execute((q,p),names))
        if verify((q,p),twice_rule(p)[1]):
            check(all(x!=y for x,y in zip((a,b,c),names)))
    print("Integration: 36 symbolic compositions agree with execution")

if __name__ == "__main__":
    f4()
    f5()
    f6()
    f7()
    integrated()
