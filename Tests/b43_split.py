"""B4.3e. Compare symbolic answers with brute force on small domains.
Time is not used as a correctness criterion. Counts include nonterminal nodes only.
"""
import json
import re
import sys
from itertools import product,combinations
from pathlib import Path
from time import perf_counter

from b43_interrupt import OBS, KEEP, SWITCH, refine, partitions
from b43_sources import ROOT
sys.path.insert(0, str(ROOT / "research" / "scripts"))
from completion_split import Arena, Limit, analyze, messages


def subsets(seq):
    return [c for i in range(len(seq)+1) for c in combinations(seq,i)]


def project(points,cols):
    return {tuple(row[i] for i in cols) for row in points}


def functional(points,visible,keys):
    return len(project(points,keys))==len(project(points,keys+visible))


def oracle():
    # Check each of the 256 relations, including the false root.
    names=(0,1,2)
    xs=list(product((0,1),repeat=3))
    choices=subsets(names)
    cuts=queries=0
    for mask in range(256):
        pts={p for i,p in enumerate(xs) if mask>>i&1}
        a=Arena(names)
        r=0
        for p in pts:
            r=a.apply("or",r,a.cube(dict(enumerate(p))))
        assert a.count(r)==len(pts)
        assert {x for x in xs if a.check(r,x)[0]}==pts
        if not pts:
            assert a.route(r,r,{})["status"]=="inconsistent"
            assert a.questions(r,names,names)["status"]=="inconsistent"
            continue
        blocks,cores=a.split(r)
        # Minimality of each forbidden partial assignment.
        for core in cores:
            cuts+=1
            assert not any(all(p[k]==v for k,v in core.items()) for p in pts)
            for skip in core:
                assert any(all(p[k]==v for k,v in core.items() if k!=skip) for p in pts)
        # Every exact bipartition is a union of blocks, and conversely.
        assert a.meet(*(b for _,b in blocks))==r
        for left in choices:
            right=tuple(k for k in names if k not in left)
            independent=len(pts)==len(project(pts,left))*len(project(pts,right))
            assert independent==all(b<=set(left) or b.isdisjoint(left) for b,_ in blocks)
            assert a.count(a.project(r,left))==len(project(pts,left))*(2**len(right))
            for v in product((0,1),repeat=len(left)):
                keep={p for p in pts if tuple(p[i] for i in left)==v}
                reduced=a.meet(r,a.cube(dict(zip(left,v))))
                assert a.count(reduced)==len(keep)
                if keep:
                    forced={i:p[0] for i in names if len(p:=tuple(project(keep,(i,))))==1}
                    assert a.forced(reduced,reduced)=={i:v[0] for i,v in forced.items()}
        for public,ask in product(choices,repeat=2):
            queries+=1
            ans=a.questions(r,public,ask)
            key=next((k for k in subsets(ask) if functional(pts,public,k)),None)
            tree=a.dialogue(r,public,ask)
            if key is None:
                assert tree["status"]=="insufficient"
                assert ans["status"]=="insufficient"
                x,y=[tuple(row[i] for i in names) for row in ans["pair"]]
                assert x in pts and y in pts and len(project([x,y],ask))==1
                assert len(project([x,y],public))>1
            else:
                assert tree["status"]=="exact"
                def cost(rows):
                    if len(project(rows,public))==1: return 0
                    return 1+min(max(cost([p for p in rows if p[i]==b]) for b in (0,1))
                                 for i in ask if len(project(rows,(i,)))>1)
                assert tree["tree"]["depth"]==cost(pts)
                q=tuple(ans["questions"])
                assert len(q)==len(key) and set(q)<=set(ask) and functional(pts,public,q)
    print("e1/e2/e4: 256 relations, minimal conflicts",cuts,"question problems",queries)


def safety():
    a=Arena("xyz")
    parity=a.neg(a.apply("xor",a.apply("xor",a.literal("x"),a.literal("y")),a.literal("z")))
    assert all(a.project(parity,k)==1 for k in combinations("xyz",2))
    parts,cores=a.split(parity)
    assert len(parts)==1 and len(cores[0])==3
    assert len(a.split(a.meet(parity,a.literal("x")))[0])==2
    assert a.route(0,1,{})=={"status":"unknown"}
    assert a.route(a.literal("x"),1,{"x":"agent"})=={"status":"unknown","slot":"x"}
    assert a.route(a.literal("x"),1,{})["witness"]["x"]==1
    assert a.questions(parity,"xyz","xyz",limit=1)["status"]=="unknown"
    # When a shared switch is fixed, the other two parts become independent.
    guard=a.apply("or",a.literal("x"),a.equal("y","z"))
    assert len(a.split(guard)[0])==1
    assert len(a.split(a.meet(guard,a.literal("x")))[0])==3
    # Compare all lower/upper bands on a 2-bit space, allowing unknown cases.
    b=Arena("pq")
    cubes=[b.cube(dict(zip("pq",x))) for x in product((0,1),repeat=2)]
    for band in product(range(3),repeat=4):
        lo=hi=0
        for cube,label in zip(cubes,band):
            if label: hi=b.apply("or",hi,cube)
            if label==2: lo=b.apply("or",lo,cube)
        res=b.route(lo,hi,{"p":"owner","q":"agent"})
        if not hi: assert res["status"]=="inconsistent"
        elif not lo: assert res["status"]=="unknown"
        elif res["status"] in ("agent","owner"):
            assert all(b.check(lo,w)[0] for w in res["witnesses"])
            assert {w[res["slot"]] for w in res["witnesses"]}=={0,1}
        elif res["status"]=="machine": assert b.count(hi)==1
        else: assert res["status"]=="unknown"
    print("e2/e4: parity, guarded split, insufficient evidence and 81 approximation bands passed")


def interrupt():
    # Boolean 0 means KEEP, 1 SWITCH. B4.3d checked both linear arrangements.
    a=Arena(OBS,limit=100000)
    front=sorted({e[:2] for e in OBS})
    matrix=[[(*x,age) for age in ("Early","Expired")] for x in front]
    for stage in range(5):
        policy=refine({KEEP,SWITCH},stage)
        r=a.cube({x:int(SWITCH in options) for x,options in policy.items() if len(options)==1})
        ans=messages(a,r,matrix)
        assert ans["tested"]==203
        rows=list(partitions(policy))
        expected=[min(len(set(p.values())) for p,n in rows if n>=required)
                  for required in [1,a.count(r)]]
        sizes=[ans[key]["size"] for key in ("one","all")]
        assert sizes==expected
        assert len(a.forced(r,r))==[0,6,10,11,12][stage]
        print("e3/e6: stage",stage,"solutions",a.count(r),"messages one/all",sizes)
    # Postcondition masked by early commitment: identical per-row menus,
    # but sharing an encoder removes the independent mixed alternatives.
    b=Arena("xy")
    for r,expected in [(1,[1,2]),(b.equal("x","y"),[1,1]),(b.neg(b.equal("x","y")),[2,2])]:
        assert all(b.project(r,[x])==1 for x in "xy")
        m=messages(b,r,["x","y"])
        assert [m[k]["size"] for k in ("one","all")]==expected
    assert messages(b,1,["x","y"],1)["status"]=="unknown"


def routing():
    spec=json.loads((ROOT/"Examples/B43E/Dispatch.json").read_text())
    r=analyze(spec)
    assert r["count"]==4 and r["behaviors"]==2 and r["forced"]=={"audit":1}
    assert len(r["questions"]["questions"])==1 and len(r["blocks"])==3
    assert r["next"]["status"]=="agent"
    assert sorted(t["status"] for t in r["tasks"])==["agent","machine","machine"]
    mixed=analyze({**spec,"protected":["cpu0","layout"],"askable":["cpu0","layout"],
                   "authority":{"cpu0":"owner","layout":"agent"}})
    assert sorted(t["status"] for t in mixed["tasks"])==["agent","machine","owner"]
    assert len(mixed["questions"]["questions"])==2
    for t in mixed["tasks"]:
        for w in t.get("witnesses",[t.get("witness")]):
            assert set(w)==set(t["block"])
            assert analyze(spec,w)["status"]=="exact"
    for w in analyze({**spec,"askable":["audit"]})["questions"]["pair"]:
        assert analyze(spec,w)["count"]==1
    assert analyze(spec,{"cpu0":1,"cpu1":0})["status"]=="inconsistent"
    assert analyze(spec,limit=1)["status"]=="unknown"
    assert analyze({**spec,"authority":{"cpu0":"agent","cpu1":"owner"}})["next"]["status"]=="owner"
    assert analyze({**spec,"askable":["audit"]})["questions"]["status"]=="insufficient"
    for b in range(2):
        r=analyze(spec,{"cpu0":b})
        assert r["count"]==2 and r["behaviors"]==1 and r["next"]["status"]=="machine"
        assert r["forced"]["cpu1"]==r["forced"]["running"]==b
        assert r["forced"]["queued"]!=b
    print("e4: delegation, conflict, missing observation, both replies and automatic witness passed")


def allocator():
    # Read only the flat case rows of three fixed B4.3b fixtures.
    profiles={}
    for impl,start in [("Low","S3"),("High","S0"),("Recent","Prefer0"),("Recent","Prefer1")]:
        src=(ROOT/f"Examples/B43B/{impl}.yuta").read_text()
        rows=re.findall(r"(\w+)\((\w+)\) => (\w+)\((\w+)\);",src)
        table={(op,x):(out,y) for op,x,out,y in rows}
        assert len(rows)==len(table)==(15 if impl=="Recent" else 12)
        def observe(ops):
            state=start
            for op in ops:
                out,state=table[op,state]
                assert out in ({"Got0","Got1"} if op=="Take" else {"Released"})
            return int(out[-1])
        profiles[impl,start]=tuple(observe(ops) for ops in [
            ["Take"],["Take","Take","Release1","Release0","Take"],
            ["Take","Take","Release0","Release1","Take"]])
    assert list(profiles.values())==[(0,0,0),(1,1,1),(0,0,1),(1,0,1)]
    cols=["first","after0","after1"]
    a=Arena(cols)
    r=0
    for row in profiles.values():
        r=a.apply("or",r,a.cube(dict(zip(cols,row))))
    assert len(a.questions(r,cols,cols)["questions"])==3
    assert a.questions(r,cols,["first"])["status"]=="insufficient"
    tree=a.dialogue(r,cols,cols)["tree"]
    assert tree["depth"]==2 and tree["slot"]=="first"
    assert [t["slot"] for t in tree["children"]]==["after1","after0"]
    assert a.dialogue(r,cols,cols,1)["status"]=="unknown"
    for row in profiles.values():
        point=dict(zip(cols,row))
        t=tree
        while t["depth"]: t=t["children"][point[t["slot"]]]
        assert t["witness"]==point
    print("e4/e6: B4.3b profiles",list(profiles.values()),"fixed 3, adaptive 2")


def scale():
    # y_i is the matching evidence for x_i. Reorder identical constraints.
    for n in (4,8,12,16,64):
        xs=[f"x{i}" for i in range(n)]
        ys=[f"y{i}" for i in range(n)]
        for order in ("paired","grouped"):
            names=[k for pair in zip(xs,ys) for k in pair] if order=="paired" else xs+ys
            a=Arena(names,limit=50000)
            try:
                r=1
                for x,y in reversed(list(zip(xs,ys))):
                    r=a.meet(r,a.equal(x,y))
            except Limit:
                assert order=="grouped" and n>=16
                print("e5:",n,order,"unknown after",len(a.unique),"nodes")
                continue
            assert a.count(r)==2**n
            assert a.size(r)==(3*n if order=="paired" else 3*(2**n-1))
            visits=a.visits
            if order=="paired":
                parts,cuts=a.split(r)
                assert {b for b,_ in parts}=={frozenset(z) for z in zip(xs,ys)}
                assert len(cuts)==n
                if n==64:
                    assert a.count(r)==18446744073709551616
            print("e5:",n,order,"root",a.size(r),"build visits",visits,
                  "extra split visits",a.visits-visits,"allocated",len(a.unique))
    # Count actual primitive tests for the same final witness, no verification shortcut.
    bad={**dict.fromkeys(xs+ys,1),"y0":0}
    full=lambda row: all(row[x]==row[y] for x,y in zip(xs,ys))
    assert not full(bad)
    # Old local proofs are reused only for unchanged factors and bindings.
    before=dict.fromkeys(xs+ys,0)
    assert full(before)
    checks=local=0
    for j in range(len(xs)):
        for u,v in product((0,1),repeat=2):
            after={**before,xs[j]:u,ys[j]:v}
            local+=1
            ok=True
            for x,y in zip(xs,ys):
                checks+=1
                if after[x]!=after[y]:
                    ok=False
                    break
            assert (after[xs[j]]==after[ys[j]])==ok==full(after)
    assert (checks,local)==(12352,256)
    print("e5: primitive equality checks full/local",checks,local)
    b=Arena(xs)
    root=b.meet(*(b.equal(x,xs[0]) for x in xs[1:]))
    assert len(b.questions(root,xs,xs)["questions"])==1
    assert b.dialogue(root,xs,xs)["tree"]["depth"]==1
    print("e5: 64 fixed pairs, 256 one-pair updates match fresh global checks")


if __name__=="__main__":
    start=perf_counter()
    oracle()
    safety()
    interrupt()
    routing()
    allocator()
    scale()
    print("elapsed seconds",round(perf_counter()-start,3))
