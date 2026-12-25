"""Two threads after saving a timer interrupt frame. No hardware transition is assumed checked."""
from functools import lru_cache
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from b43_sources import ROOT, BIN, accepted
from subprocess import run

GEN = BIN.with_name("yuta-gen")
VM = BIN.with_name("yuta-old")
OBS = list(product(("Masked","Open"),("Lower","Equal","Higher"),("Early","Expired")))
KEEP = ("current","ready")
SWITCH = ("ready","current")


def moves():
    choices = [[("Thread","T"),("running",x),("queued",y)]
               for x,y in product(("current","ready"),repeat=2)]
    rows = accepted("pair",choices)
    actions = {(dict(q)["running"],dict(q)["queued"]) for q,_ in rows}
    assert actions=={KEEP,SWITCH}
    return actions


def refine(actions,level):
    out = {}
    for event in OBS:
        gate,prio,age = event
        opts = set(actions)
        # Additional requirements, not assumptions about arbitrary OSes.
        if level>=1 and gate=="Masked":
            opts &= {KEEP}
        if level>=2 and gate=="Open" and prio!="Equal":
            opts &= {SWITCH if prio=="Higher" else KEEP}
        if level>=3 and gate=="Open" and prio=="Equal" and age=="Early":
            opts &= {KEEP}
        if level>=4 and gate=="Open" and prio=="Equal" and age=="Expired":
            opts &= {SWITCH}
        out[event]=opts
    return out


def count(policy,fields):
    # The same visible observation has to admit ONE shared local decision.
    groups={}
    for event,opts in policy.items():
        key=tuple(event[i] for i in fields)
        groups[key]=groups.get(key,opts)&opts
    total=1
    for opts in groups.values():
        total*=len(opts)
    return total


def smallest(policy):
    # Minimum leaf count within trees testing one whole field at a time.
    @lru_cache(None)
    def solve(events,fields):
        common=set.intersection(*(policy[e] for e in events))
        if common:
            return 1,0
        return min(combine(events,fields,i) for i in fields)
    def combine(events,fields,i):
        sub=[solve(tuple(e for e in events if e[i]==v),tuple(j for j in fields if j!=i))
             for v in {e[i] for e in events}]
        return sum(x for x,_ in sub),1+max(d for _,d in sub)
    return solve(tuple(OBS),(0,1,2))


def partitions(policy):
    # All partitions of (gate,priority) at the boundary with age. Canonical
    # first-use labels ensure that message renamings are counted just once.
    front = sorted({e[:2] for e in OBS})
    def enumerate_parts(ids):
        if len(ids)==len(front):
            yield dict(zip(front,ids))
        else:
            for m in range(max(ids,default=-1)+2):
                yield from enumerate_parts(ids+[m])
    for encoder in enumerate_parts([]):
        common={}
        for (gate,prio,age),options in policy.items():
            key=encoder[gate,prio],age
            common[key]=common.get(key,options)&options
        ways=1
        for choices in common.values():
            ways*=len(choices)
        yield encoder,ways


def split_test(actions):
    broad=refine(actions,3)
    full=refine(actions,4)
    for policy in (broad,full):
        rows=list(partitions(policy))
        assert len(rows)==203
        total=count(policy,(0,1,2))
        one=min(len(set(enc.values())) for enc,n in rows if n)
        every=min(len(set(enc.values())) for enc,n in rows if n==total)
        assert (one,every)==((2,3) if total==2 else (3,3))
        print("front partitions",len(rows),"minimum messages for one/all",one,every)
    best=[enc for enc,n in rows if n and len(set(enc.values()))==3]
    assert len(best)==1
    enc,=best
    assert len({enc[k] for k in enc if k[0]=="Masked" or k[1]=="Lower"})==1
    print("minimum full interface",enc)


def contract(policy):
    # This elaboration assumes exactly two distinct linear roles. An explicit
    # policy must be supplied for all choices before equations are emitted.
    lines=["Spec Dispatch {",
           "  inductive Gate { Masked; Open; }",
           "  inductive Priority { Lower; Equal; Higher; }",
           "  inductive Age { Early; Expired; }",
           "  inductive Thread { T0; T1; }",
           "  inductive Input { Tick(Gate, Priority, Age, Thread, Thread); }",
           "  inductive Result { Resume(Thread, Thread); }",
           "  fn reuse dispatch(linear event: Input): Result;"]
    for i,e in enumerate(OBS):
        if len(policy[e])!=1:
            raise ValueError("missing policy decision")
        x,y=next(iter(policy[e]))
        lines.append(f"  law rule{i} : dispatch(Tick({', '.join(e)}, current, ready)) = Resume({x}, {y});")
    return "\n".join(lines+["}",""])


def invoke(*args,ok=True):
    p=run(args,capture_output=True,text=True,timeout=30,cwd=ROOT)
    assert p.returncode==(0 if ok else 1),(args,p.stderr)
    return p.stdout.strip()


def test(d):
    actions=moves()
    split_test(actions)
    rows=[]
    for i in range(5):
        policy=refine(actions,i)
        fixed=sum(len(v)==1 for v in policy.values())
        n=count(policy,(0,1,2))
        # Independent exhaustive oracle on 2^12 deterministic tables.
        actual=sum(all(a in policy[e] for e,a in zip(OBS,table))
                   for table in product(actions,repeat=len(OBS)))
        assert n==actual
        rows.append((fixed,n))
        print("layer",i,"fixed",fixed,"tables",n,"min (leaves,depth)",smallest(policy))
    assert rows==[(0,4096),(6,64),(10,4),(11,2),(12,1)]
    assert all(count(policy,tuple(j for j in range(3) if i!=j))==0 for i in range(3))
    assert count(refine(actions,3),(0,1))==1
    assert count(refine(actions,3),(0,1,2))==2
    broad=refine(actions,3)
    try:
        contract(broad)
    except ValueError:
        pass
    else:
        raise AssertionError("unrequested tie-break")
    other={**broad,("Open","Equal","Expired"):{KEEP}}
    # Two policies that refine the same relational target. Check their
    # exact contracts separately, then compare observations to the fixed goal.
    for j,chosen in enumerate([policy,other]):
        out=d/str(j)
        spec=d/f"{j}.yuta"
        spec.write_text(contract(chosen))
        invoke(GEN,spec,out)
        cmd=[VM,"verify",spec,out/"Impl.yuta",out/"Proof.yuta"]
        invoke(*cmd)
        for e in OBS:
            for current,ready in product(("T0","T1"), repeat=2):
                expr=f"Tick({', '.join(e)}, {current}, {ready})"
                result=invoke(*cmd,"dispatch",expr)
                env=dict(current=current,ready=ready)
                def outputs(choice):
                    return {f"Resume({env[x]}, {env[y]})" for x,y in choice}
                assert result in outputs(broad[e]) and result in outputs(chosen[e])
    for i in range(2):
        invoke(VM,"verify",d/f"{i}.yuta",d/str(1-i)/"Impl.yuta",
               d/str(1-i)/"Proof.yuta",ok=False)
    # Local freedom does not imply independent exchange under a shared policy.
    for k in (1,2,4,8,16):
        common=sum(len(set(xs))==1 for xs in product(actions,repeat=k))
        assert common==2
        print("independent sites",k,"tables",2**k,"uniform policies",common)
    print("2 generated implementation/proof pairs, 96 executions and 2 cross-rejections passed")


if __name__=="__main__":
    with TemporaryDirectory() as tmp:
        test(Path(tmp))
