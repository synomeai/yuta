"""Cross-check compare against named (not ordinal) input/output pairs and replay."""
from dataclasses import replace
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
import json
import subprocess
from b40_boundary import Basis, Offer, YUTA, read, mirror, swap, row

bits=list(product(range(2),repeat=4))
names=list(map(row,bits))
B=Basis(read("","Order"),read("Cells","Spec"))
OLD=Offer(B,read("Order","Impl"),read("Order","Proof"),read("Cells","Impl"),read("Cells","Proof"))
WEAK=replace(OLD,proposed=replace(B,target=read("","Weak").replace("Weak","Order")),
             code=read("Weak","Impl").replace("Spec.Weak","Spec.Order"),
             proof=read("Weak","Proof").replace("Spec.Weak","Spec.Order"))
REV=replace(OLD,proposed=replace(B,cells=swap(B.cells)),
            cells_code=swap(OLD.cells_code),cells_proof=swap(OLD.cells_proof))

def put(path,offer):
    lib=path/"Library"
    lib.mkdir(parents=True,exist_ok=True)
    for root,parts in ((path,(offer.proposed.target,offer.code,offer.proof)),
                       (lib,(offer.proposed.cells,offer.cells_code,offer.cells_proof))):
        for name,value in zip(("Spec","Impl","Proof"),parts):
            (root/(name+".yuta")).write_text(value)

def call(args,code=0):
    p=subprocess.run([YUTA,*args],capture_output=True,text=True,timeout=30)
    assert p.returncode==code,(args,p.returncode,p.stderr,p.stdout[:120])
    return p.stdout

def compare(d,x,y,old=None,new=None,code=0):
    put(d/"old",x)
    put(d/"new",y)
    args=["compare",d/"old",d/"new"]
    for key,values in (("old",old),("new",new)):
        if values is not None:
            path=d/(key+".json")
            path.write_text(json.dumps(values))
            args.extend(["--"+key+"-inputs",path])
    return json.loads(call(args,code))

def accepted(r,k):
    return r[k]["status"]=="verified"

def relation(laws,rev=False,inputs=None):
    return {(row(x),row(y)) for x,y in product(bits,repeat=2)
            if (inputs is not None and row(x) not in inputs) or
            all(sum(x)==sum(y) if i==3 else
                (y[i]>=y[i+1] if rev else y[i]<=y[i+1]) for i in laws)}

def check(r,a,b):
    q=r["contract"]
    assert q["oldToNew"]==(a<=b) and q["newToOld"]==(b<=a)
    for key,example,diff in [("oldOnly","lostExample",a-b),("newOnly","addedExample",b-a)]:
        assert q[key]==len(diff)
        w=q[example]
        if diff: assert (w["input"],w["output"]) in diff
        else: assert w is None
    assert r["status"]=="compared"
    for key,source,target in [("oldJustifiesNew",a,b),("newJustifiesOld",b,a)]:
        assert all(law["implied"] for law in r[key])==(source<=target)
        for law in r[key]:
            w=law["counterexample"]
            if law["implied"]: assert w is None
            else: assert (w["input"],w["output"]) in source-target

def proofReplay(d,r,impl):
    root=d/"new"
    (root/"Adapted.yuta").write_text(r["adaptedProof"])
    (root/"OldImpl.yuta").write_text(impl)
    call(["replay",root/"Spec.yuta",root/"Library",root/"OldImpl.yuta",root/"Adapted.yuta"])

def test(d):
    full=relation(range(4))
    for mask in range(1,16):
        keep=[i for i in range(4) if (mask>>i)&1]
        spec=B.target
        lines=[l for l in spec.splitlines() if "law " in l]
        for i,l in enumerate(lines):
            if i not in keep: spec=spec.replace(l+"\n","")
        laws=", ".join(("first","second","third","preserve")[i] for i in keep)
        pair=replace(OLD,proposed=replace(B,target=spec),
                     proof=OLD.proof.replace("first, second, third, preserve",laws))
        for x,y,a,b in [(OLD,pair,full,relation(keep)),(pair,OLD,relation(keep),full)]:
            r=compare(d,x,y)
            check(r,a,b)
            assert accepted(r,"old") and accepted(r,"new")
            assert accepted(r,"oldPairOnNew")== (mask==15)
            assert accepted(r,"oldStepsOnNew")
            assert r["oldLinkedAgainstNew"]["failures"]==0
            proofReplay(d,r,x.code)
    print("30 law comparisons, 30 independent certificate replays")

    for spec,same in [(B.target+"\n",True),(B.target.replace("first","initial"),False),
             (B.target.replace("first : le(arrange, 0, 1)","first : le(arrange, 0, 2)"),True)]:
        r=compare(d,OLD,replace(OLD,proposed=replace(B,target=spec),
                              proof=OLD.proof if same else OLD.proof.replace("first","initial")))
        assert accepted(r,"oldPairOnNew")==same and accepted(r,"oldStepsOnNew")
        if "0, 2" not in spec: check(r,full,full)
        else: assert r["contract"]["relation"]=="weaker"

    for x,y in [(OLD,WEAK),(WEAK,OLD)]:
        r=compare(d,x,y)
        assert accepted(r,"new") and accepted(r,"old")
        if x==OLD:
            assert r["newLinkedAgainstOld"]["failures"]==15
            assert not accepted(r,"oldProofOnNewImpl")
        else:
            assert not accepted(r,"oldStepsOnNew")
            assert r["oldLinkedAgainstNew"]["failures"]==15
    print("weak implementation loses 15/16 old guarantees despite passing its own spec")

    r=compare(d,OLD,REV)
    check(r,full,relation(range(4),True))
    assert set(r["changedSources"])=={"dependency","dependencyImpl","dependencyProof"}
    assert set(r["changedOperations"])=={"clear","left","middle","right"}
    assert all(accepted(r,k) for k in ["old","new","oldPairOnNew","newPairOnOld"])
    assert r["contract"]["relation"]=="incomparable"
    assert r["newLinkedAgainstOld"]["failures"]==14
    assert r["oldLinkedAgainstNew"]["failures"]==14
    assert [x["law"] for x in r["oldJustifiesNew"] if x["implied"]]==["preserve"]
    assert r["behavior"]["changedOutputs"]==14
    def only_permutation(x):
        target="\n".join(l for l in x.proposed.target.splitlines() if " : le(" not in l)
        return replace(x,proposed=replace(x.proposed,target=target),
                       proof=x.proof.replace("first, second, third, preserve","preserve"))
    perm=compare(d,only_permutation(OLD),only_permutation(REV))
    check(perm,relation([3]),relation([3],True))
    assert perm["behavior"]["changedOutputs"]==14
    assert perm["newLinkedAgainstOld"]["failures"]==0
    print("dependency reversal, unchanged entry, implementation and proof, 14/16 failures")

    # An unused operation changes its behavior, while used operations still sort.
    def clear_only(text):
        return "\n".join(swap(l) if "law reset" in l else l for l in text.split("\n"))
    code=OLD.cells_code
    lo,hi=code.index("fn clear"),code.index("  fn ",code.index("fn clear")+4)
    # Preserve case order. Only replace the results, including the old identity case.
    clear="\n".join(l.split("=>")[0]+"=> Quad(High, High, High, High);" if "=>" in l else l
                       for l in code[lo:hi].split("\n"))
    dep=replace(B,cells=clear_only(B.cells))
    ev=OLD.cells_proof.replace("whole Quad(Low, Low, Low, Low);","fields Quad(Low, Low, Low, Low);",1)
    r=compare(d,OLD,replace(OLD,proposed=dep,cells_code=code[:lo]+clear+code[hi:],cells_proof=ev))
    check(r,full,full)
    assert r["changedOperations"]==["clear"] and accepted(r,"oldPairOnNew")
    assert r["newLinkedAgainstOld"]["failures"]==0

    other=replace(OLD,code=mirror(OLD.code),proof=mirror(OLD.proof))
    r=compare(d,OLD,other)
    assert accepted(r,"new") and not accepted(r,"oldProofOnNewImpl")
    assert not r["changedOperations"] and r["newLinkedAgainstOld"]["failures"]==0
    invalid=replace(other,proof=OLD.proof)
    r=compare(d,OLD,invalid)
    assert not accepted(r,"new") and r["newLinkedAgainstOld"] is None
    for old,new in [(None,names[:3]),(names[:3],None),([],None),(names[:4],names[-4:])]:
        r=compare(d,OLD,OLD,old,new)
        check(r,relation(range(4),inputs=old),relation(range(4),inputs=new))
    bad=replace(B,target=B.target.replace("law preserve","law back : le(arrange, 3, 0);\n  law preserve"))
    incompatible=replace(OLD,proposed=bad,proof=OLD.proof.replace("third, preserve","third, back, preserve"))
    r=compare(d,OLD,incompatible)
    assert set(r["contract"]["newNoOutput"])==set(names[1:-1])
    assert r["new"]["status"]=="rejected" and r["behavior"] is None
    r=compare(d,WEAK,OLD,new=names[:1])
    assert r["oldLinkedAgainstNew"]["failures"]==0
    assert not accepted(r,"oldStepsOnNew")
    assert compare(d,OLD,OLD,new=["bad"],code=1)["status"]=="rejected"
    assert compare(d,OLD,OLD,new=names[:1]*2,code=1)["status"]=="rejected"
    rename=replace(OLD,proposed=replace(B,target=B.target.replace("Order","Other")))
    assert compare(d,OLD,rename,code=1)["status"]=="unsupported"
    print("unused dependency, alternate implementation, stale proof, input assumptions and unsupported entry passed")

if __name__=="__main__":
    with TemporaryDirectory() as tmp:
        test(Path(tmp))
