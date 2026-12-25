"""Independent table oracles for precommitment and residual interfaces."""
import sys
from itertools import product
from b43_sources import ROOT
from b43_interrupt import OBS, refine, KEEP, SWITCH
sys.path.insert(0, str(ROOT / "research" / "scripts"))
from early_commit import independent_plan, Arena, from_contract, early, plan, interface, rebuild


def proj(rows, ids):
    return {tuple(q[i] for i in ids) for q in rows}


def exhaustive():
    xs = list(product(range(2), repeat=3))
    cases = 0
    for m in range(1,256):
        a = Arena(range(3))
        rows = [q for i,q in enumerate(xs) if m>>i&1]
        r = 0
        for q in rows:
            r = a.apply("or",r,a.cube(dict(enumerate(q))))
        for flags in xs:
            p = [i for i in a.names if flags[i]]
            rest = [i for i in a.names if i not in p]
            parts = interface(a,r,p)
            assert rebuild(a,parts)==r
            assert all(a.project(g,p)==g and a.project(t,rest)==t for g,t in parts)
            for i,(g,t) in enumerate(parts):
                assert all(not a.meet(g,h) and t!=u for h,u in parts[:i])
            residuals = {frozenset(proj([q for q in rows if tuple(q[i] for i in p)==v],rest))
                         for v in proj(rows,p)}
            assert len(parts)==len(residuals)
            best = 0
            for marks in product(range(2),repeat=len(rest)):
                b = [i for i,y in zip(rest,marks) if y]
                safe = early(a,r,p,b)
                assert a.project(safe,b)==safe
                for vals in product(range(2),repeat=len(b)):
                    pins = dict(zip(b,vals))
                    keep = [q for q in rows if all(q[i]==v for i,v in pins.items())]
                    assert bool(a.meet(safe,a.cube(pins)))==(proj(keep,p)==proj(rows,p))
                if safe:
                    best = max(best,len(b))
                cases += 1
            ans = plan(a,r,p)
            assert len(ans["pins"])==best
            local = independent_plan(a,r,p,[p,rest])
            if a.meet(a.project(r,p),a.project(r,rest))==r:
                assert len(local["pins"])==best
            else:
                assert local["status"]=="coupled"
            assert a.project(a.meet(r,a.cube(ans["pins"])),p)==a.project(r,p)
    print("exact: batches",cases,"interfaces and optimal plans",255*8)


def dispatch():
    for level in range(5):
        policy = refine({KEEP,SWITCH},level)
        def ok(e,b):
            return (KEEP,SWITCH)[b] in policy[e]
        a,r = from_contract(OBS,lambda e:e,ok)
        assert a.count(r)==[4096,64,4,2,1][level]
        b,t = from_contract(OBS,lambda e:e[:2],ok)
        assert b.count(t)==[64,8,2,1,0][level]
        print("stage",level,"full",a.count(r),"without age",b.count(t))
    # Derive both output fields from postconditions, then ask only about
    # the remaining policy. Two identifiers are assumed distinct.
    policy = refine({KEEP,SWITCH},3)
    a = Arena([(e,field) for e in OBS for field in ("running","queued")])
    r = 1
    for e in OBS:
        allowed = 0
        for x,y in product(range(2),repeat=2):
            if sorted([x,y])==[0,1] and (KEEP,SWITCH)[x] in policy[e]:
                allowed = a.apply("or",allowed,a.cube({(e,"running"):x,(e,"queued"):y}))
        r = a.meet(r,allowed)
    public = [(e,"running") for e in OBS]
    assert len(a.forced(r,r))==22
    assert a.dialogue(r,public,public)["tree"]["depth"]==1
    ans = plan(a,r,public)
    assert len(ans["pins"])==11
    for v in (0,1):
        q = a.meet(r,a.cube(ans["pins"]),a.literal((("Open","Equal","Expired"),"running"),v))
        assert a.count(q)==1
        row = a.pick(q)
        for e in OBS:
            move = tuple(("current","ready")[row[e,k]] for k in ("running","queued"))
            assert move in policy[e]
    print("24 output fields, 22 forced, 1 protected decision, 1 delayed consequence")


def counterexamples():
    a = Arena("xyp")
    r = a.neg(a.apply("xor",a.apply("xor",a.literal("x"),a.literal("y")),a.literal("p")))
    assert early(a,r,"p","x")==early(a,r,"p","y")==1
    assert early(a,r,"p","xy")==0 and len(plan(a,r,"p")["pins"])==1
    assert plan(a,r,"p",1)["status"]=="unknown"
    assert len(interface(a,r,"xy"))==2
    # Existence after seeing p cannot justify an earlier fixed decision.
    assert not early(a,a.equal("x","p"),"p","x")
    # Preserving p without preserving the pair (p,y).
    assert early(a,r,"py","x")==0
    print("joint commitment, quantifier order, expanded protected scope, limits passed")


def scale():
    for n in [4,8,16,64]:
        groups = [(3*i,3*i+1,3*i+2) for i in range(n)]
        a = Arena(range(3*n),limit=150000)
        r = 1
        for x,y,p in reversed(groups):
            r = a.meet(r,a.neg(a.apply("xor",a.apply("xor",a.literal(x),a.literal(y)),a.literal(p))))
        public = [p for x,y,p in groups]
        local = independent_plan(a,r,public,groups,256)
        assert len(local["pins"])==n and local["tests"]==2*n
        if n<=8:
            whole = plan(a,r,public,256)
            if n==4:
                assert len(whole["pins"])==n
            else:
                assert whole["status"]=="unknown"
            print(n,"global",whole.get("tests",whole["status"]),"local",local["tests"])
        else:
            print(n,"local",local["tests"])


if __name__=="__main__":
    exhaustive()
    dispatch()
    counterexamples()
    scale()
