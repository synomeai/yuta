"""No Proof input to the experiment. Old certificates go to a fresh product process."""
import json
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "Examples"
BIN = ROOT / ".lake/build/bin"


def read(name):
    return (EX / (name+".yuta")).read_text()


def suite(d):
    spec, impl, cert = [d/(s+".yuta") for s in ("Spec", "Impl", "Proof")]
    def verify(text, success=True):
        cert.write_text(text)
        r = run([BIN/"yuta-old","verify",spec,impl,cert],capture_output=True,text=True,timeout=90)
        assert r.returncode == (0 if success else 1), (text, r.stderr)
        return r.stderr

    def test(s, i, status="rechecked"):
        spec.write_text(s)
        impl.write_text(i)
        cert.unlink(missing_ok=True)
        r = run([BIN/"evidence-review",spec,impl],capture_output=True,text=True,timeout=90)
        if status == "invalid":
            assert r.returncode == 1 and not r.stdout, (i,r)
            return r.stderr
        assert r.returncode == (0 if status=="rechecked" else 3), (i,r)
        data = json.loads(r.stdout)
        assert data["status"] == status, (i,data)
        if status == "rechecked":
            assert not data["residuals"] and not data["mixed"]
            verify(data["proof"])
        else:
            assert data["proof"] is None
        return data

    totals = [0]*4
    for a,b in [("B60/Spec","B60/Impl"),("B60/Spec","B61/Impl"),
                ("B50/Spec","B50/Split"),("B31/Cells/Spec","B31/Cells/Impl"),
                ("B43/Queue/Spec","B43/Queue/Preview/Impl"),
                ("B30/Format","B30/direct/Impl"),("B30/Format","B30/rebuild/Impl"),
                *((f"Data/{k}/Spec",f"Data/{k}/Impl") for k in ["Nat","List","Tree"])]:
        row = test(read(a),read(b))
        if b=="B60/Impl":
            original = row["proof"]
        if b=="B61/Impl":
            assert original == row["proof"]
        counts = [row[k] for k in ("laws","goals","checkedLeaves","splits")]
        print(b, counts, flush=True)
        totals = [x+y for x,y in zip(totals,counts)]
    print("totals",totals,flush=True)

    # Reconstruct the B4.2 relation by projection and compare to all 64 pairs.
    s = read("B42/Spec")
    accepted = 0
    for values in product(*[(x,"src") for x in "AABB"]):
        i = read("B42/Draft")
        for name,v in zip(["first","second","third","fourth"],values):
            i = i.replace("?"+name,v)
        ok = all(values[j:j+2].count("src") < 2 for j in (0,2))
        result = test(s,i,"rechecked" if ok else "invalid")
        if not ok:
            assert "must be used once" in result
        for a,b in product(("whole","fields"),repeat=2):
            p = read("B42/Proof").replace("whole A",a+" A").replace("fields B",b+" B")
            match = ok and a+" A;" in result["proof"] and b+" B;" in result["proof"]
            verify(p,match)
            accepted += int(match)
    assert accepted == 9
    print("B4.2: 9/16 implementations, 9/64 pairs, no ambiguous witness",flush=True)

    s = read("B32/Identity")
    def box(body):
        return "Impl I : Spec.Identity { fn same(x) { "+body+" } }"
    a = test(s,box("case x { One(_) => x; }"))
    b = test(s,box("case x { One(z) => One(z); }"))
    assert "whole One" in a["proof"] and "fields One" in b["proof"]
    assert "wrong evidence" in verify(a["proof"],False)
    # Same whole evidence, with a callee that takes the box apart.
    c = test(s,box("case x { One(_) => remake(x); }")[:-1] +
             " fn reuse remake(linear v: Box): Box { case v { One(y) => One(y); } } }")
    assert c["proof"] == a["proof"]
    # The direct body is a bound variable, not a whole-input pattern.
    assert test(s,box("x"))["proof"] == b["proof"]
    for first,second in product(("x","One(A)","One(B)"), repeat=2):
        correct = first != "One(B)" and second != "One(A)"
        mixed = (first=="x") != (second=="x")
        status = ("value-only" if mixed else "rechecked") if correct else "counterexample"
        r = test(s,box("case x { One(A) => "+first+"; One(B) => "+second+"; }"),status)
        assert r["splits"] == 1
        if not correct:
            assert len(r["residuals"]) == int(first=="One(B)")+int(second=="One(A)")
        elif mixed:
            assert r["checkedLeaves"]==2 and len(r["mixed"])==1
            for proof in (a["proof"], b["proof"]):
                assert "wrong evidence" in verify(proof,False)
    print("two refinements: 2 uniform, 2 mixed, 5 wrong",flush=True)
    # An open symbolic mismatch need not be a counterexample. The two
    # variables have the same unique inhabitant.
    unit = """Spec U { inductive Unit { Only; } inductive Pair { Both(Unit,Unit); }
      fn reuse keep(linear z: Pair): Pair;
      law id : keep(Both(x,y)) = Both(x,y); }"""
    swap = "Impl S : Spec.U { fn keep(z) { case z { Both(x,y) => Both(y,x); } } }"
    r = test(unit,swap,"finite-review")
    assert r["finiteTrials"] == 1 and not r["residuals"]
    bits = test(unit.replace("Only;", "Only; Other;"), swap, "counterexample")
    assert bits["finiteTrials"]==4 and len(bits["residuals"])==2
    assert all(x["input"]!=x["actual"] and not x["variables"] for x in bits["residuals"])
    large = test(unit.replace("Only;", " ".join(f"V{i};" for i in range(9))),swap,"pending")
    assert large["finiteTrials"]==0 and large["residuals"][0]["reason"]=="symbolic mismatch"
    assert test(unit,swap,"finite-review")["proof"] is None
    assert run([BIN/"yuta-old","run",spec,"--impl",impl,"Both(Only,Only)"],text=True,
               capture_output=True,check=True).stdout.strip()=="Both(Only, Only)"
    nat = read("Data/Nat/Spec").replace("= k;", "= Succ(k);")
    folded = read("Data/Nat/Impl").replace("case n","fold n").replace("=> k;","=> Succ(k);")
    r = test(nat,folded,"pending")
    assert r["checkedLeaves"] == 1 and len(r["residuals"])==1
    goal, = r["residuals"]
    assert goal["variables"] == {"k":"Arithmetic.Nat"} and goal["law"]=="cancel"
    assert goal["input"]==goal["expected"]=="Succ(k)" and "induction" in goal["reason"]
    assert "missing branch" in test(nat.split("law cancel")[0]+"}",folded,"invalid")
    assert "cyclic" in test(s,box("same(x)"),"invalid")
    tower = " ".join(f"fn reuse h{j}(linear v: Box): Box {{ h{j-1}(h{j-1}(v)) }}" for j in range(1,18))
    t = test(s,box("h17(x)")[:-1]+"fn reuse h0(linear v: Box): Box { v } "+tower+" }","pending")
    assert "budget exhausted" in t["residuals"][0]["reason"]
    print("only unresolved typed goals retained, invalid inputs rejected, budget fails closed")


if __name__ == "__main__":
    with TemporaryDirectory() as root:
        suite(Path(root))
