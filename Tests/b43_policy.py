"""B4.3b. Native acceptance boundaries and a separate stateful contract experiment."""
from pathlib import Path
from itertools import product
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "research" / "scripts"))
from b43_policy import EX, OPS, REPLIES, VM, run, load_policy, implementation, evaluate, explore


def reject(*args, reason):
    p = subprocess.run(args,text=True,capture_output=True,timeout=60)
    assert p.returncode == 1 and reason in p.stderr, (args,p.returncode,p.stderr)


def native(d):
    # Keep the proof symbolic. Replay must check both arms internally.
    identity = ROOT/"Examples/B32/Identity.yuta"
    split = d/"Split.yuta"
    proof = d/"Proof.yuta"
    raw = d/"Raw.yuta"
    proof.write_text("Proof Id : Spec.Identity for Impl.I { fn identity { fields One(v); } }")
    def provider(body):
        split.write_text("Impl I : Spec.Identity { fn same(x) { case x { "+body+" } } }")
        raw.write_text(identity.read_text().split("  law")[0]+"}\n"+split.read_text())
    provider("One(v) => One(v);")
    run(VM,"verify",identity,split,proof)
    provider("One(A) => One(A); One(B) => One(B);")
    run(VM,"check",raw)
    for v in ("One(A)","One(B)"):
        assert run(VM,"run",raw,v)==v
    run(VM,"verify",identity,split,proof)
    provider("One(A) => One(A); One(B) => One(A);")
    reject(VM,"verify",identity,split,proof,reason="symbolic result violates law")
    provider("One(A) => One(A); One(B) => One(B);")
    proof.write_text(proof.read_text().replace("fields One(v);","fields One(A); fields One(B);"))
    reject(VM,"verify",identity,split,proof,reason="incomplete proof")

    # Whole-chain preservation does not imply per-operation preservation.
    flip = ROOT/"Examples/B32/Flip"
    spec = d/"Conserve.yuta"
    spec.write_text("""Spec Conserve { use Spec.Flip;
  fn reuse same(linear x: Box): Box;
  law keep : permutation(same);
}""")
    split.write_text("Impl Twice : Spec.Conserve { fn same(x) { flip(flip(x)) } }")
    proof.write_text("""Proof Steps : Spec.Conserve for Impl.Twice {
  fn same { apply flip(2); apply flip(2); discharge(keep); }
}""")
    reject(VM,"replay",spec,flip,split,proof,reason="local permutation")
    for v in ("One(A)","One(B)"):
        def flip_once(x):
            return run(VM,"verify",*(flip/(f+".yuta") for f in ("Spec","Impl","Proof")),"flip",x)
        assert flip_once(flip_once(v)) == v

    # The same public relational target admits genuinely different results.
    base = ROOT/"Examples/B31"
    source = (base/"Order.yuta").read_text()
    spec.write_text("".join(l for l in source.splitlines(True) if "law second" not in l and "law third" not in l))
    answers = []
    for steps in [("left",),("left","right")]:
        body = "x"
        for step in steps:
            body = f"{step}({body})"
        split.write_text("Impl Plan : Spec.Order { fn arrange(x) { "+body+" } }")
        proof.write_text("Proof Steps : Spec.Order for Impl.Plan { fn arrange { apply left(12); "+
                         ("apply right(9);" if len(steps)==2 else "")+" discharge(first, preserve); } }")
        answers.append(run(VM,"replay",spec,base/"Cells",split,proof,"Quad(High, Low, High, Low)"))
    assert answers == ["Quad(Low, High, High, Low)","Quad(Low, High, Low, High)"]
    print("native: split identity accepted, broken arm and double flip rejected; partial order accepts",answers)


def stateful(d):
    policy = load_policy(d)
    views = {}
    tables = {}
    for name,start in [("Low","S3"),("High","S0"),("Recent","Prefer0")]:
        file = EX/(name+".yuta")
        result = evaluate(policy,file,start,d)
        assert result["status"]=="certified-table", result
        v = {c:s for s,c in result["pairs"]}
        assert len(v)==len(result["pairs"])==(5 if name=="Recent" else 4)
        views[name] = v
        step = implementation(file,d)
        table = {(c,a):step(c,a) for c,a in product(v,OPS)}
        tables[name] = table
        # Every single-entry change with the same state alphabet and public reply alphabet.
        counts = {"simulation":0,"counterexample":0}
        for key in table:
            for edge in product(REPLIES,v):
                if edge==table[key]:
                    continue
                changed = {**table,key:edge}
                status = explore(policy,lambda c,a:changed[c,a],start)["status"]
                counts[status]+=1
        print(name, "view",v,"one-edge mutations",counts)
    assert views["Recent"]["Prefer0"]==views["Recent"]["Prefer1"]=="Both"
    assert tables["Recent"]["Prefer0","Take"][0]!=tables["Recent"]["Prefer1","Take"][0]
    # A physical state copy does not establish the migration invariant.
    assert all(views["High"][c]!=s for c,s in views["Low"].items())
    move = {c:next(k for k,t in views["High"].items() if t==s) for c,s in views["Low"].items()}
    assert all(views["High"][move[c]]==s for c,s in views["Low"].items())
    print("Low -> High migration",move)

    low = tables["Low"]
    step = lambda c,a:low[c,a]
    assert explore(policy,step,"S3",limit=1)["status"]=="unknown"
    # Every first reply of this mutant is legal. Only a later call exposes it.
    mutant = d/"Stale.yuta"
    src = (EX/"Low.yuta").read_text()
    mutant.write_text(src.replace("Got0(S2)","Got0(S3)"))
    result = evaluate(policy,mutant,"S3",d,states=list(views["Low"]))
    assert result["status"]=="counterexample" and [v["observed"] for v in result["prefix"]]==["Got0"]
    assert result["observed"]=="Got0" and result["allowed"]=={"Got1":"Neither"}
    print("shortest failure",result)
    # Test repairs at the earlier write, without prescribing the desired algorithm.
    choices = []
    for edge in product(REPLIES,views["Low"]):
        edits = {**low,("S3","Take"):edge}
        if explore(policy,lambda c,a:edits[c,a],"S3")["status"]=="simulation":
            choices.append(edge)
    assert set(choices)=={("Got0","S2"),("Got1","S1")}
    hint, = result["hints"]
    assert not hint["pending"]
    assert {(e["reply"],e["nextPrivate"]) for e in hint["proposals"]}==set(choices)
    for output,state in choices:
        fixed = d/"Fixed.yuta"
        fixed.write_text(src.replace("Got0(S2)",f"{output}({state})"))
        assert evaluate(policy,fixed,"S3",d)["status"]=="certified-table"
    print("admissible repairs at Take(S3)",choices)
    # Matching safety alone permits a service that always refuses.
    refuse = lambda c,a: ("Busy",c) if a=="Take" else step(c,a)
    weak = {k:({**ds,"Busy":k[0]} if k[1]=="Take" else ds) for k,ds in policy.items()}
    assert explore(weak,refuse,"S3")["status"]=="simulation"
    assert explore(policy,refuse,"S3")["status"]=="counterexample"
    # Correlation: the separate projections accept a wrong successor.
    edges = policy["Both","Take"]
    assert "Got0" in edges and "Only0" in edges.values() and edges["Got0"]!="Only0"
    # Progress obligations and non-unique observable histories are not inferred.
    print("bounded unknown, weak refusal and projection counterexample passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        native(Path(tmp))
        stateful(Path(tmp))
