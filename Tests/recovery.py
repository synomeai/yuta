"""A7.6–12: infer from an interface and implementations, never a supplied law."""
from itertools import permutations, product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
A6 = ROOT / "Examples/A6"
A7 = ROOT / "Examples/A7"
API = A7 / "Interface.yuta"
OLD = A6 / "Write.yuta"
BAD = A7 / "Generated/Counterexample.yuta"
TARGET = A6 / "Buffer.yuta"


def call(tool, *args, code=0):
    p = run([ROOT / ".lake/build/bin" / tool, *map(str, args)], text=True,
            capture_output=True, timeout=30)
    assert p.returncode == code, (args, p.returncode, p.stdout, p.stderr)
    return p.stdout + p.stderr


def infer(dst, *sources, api=API, code=0):
    msg = call("yuta7", "--infer-store", api, dst, *sources, code=code)
    if code:
        assert not dst.exists()
        return msg
    assert f"verified={len(sources)}" in msg
    for n, original in enumerate(sources, 1):
        case = dst / str(n)
        assert (case / "Write.yuta").read_bytes() == original.read_bytes()
        verify(case)
    return msg


def verify(case, target=None, code=0):
    return call("yuta4", "Store", "Impl.Write", "Proof.Guarantees", "--",
                target or case / "Buffer.yuta", case / "Write.yuta",
                case / "Guarantees.yuta", code=code)


def differential(d, spec, name, count, fallback=False, reference=None):
    out = d/("guided-" + name)
    if reference is None:
        reference = d/("reference-" + name)
        call("yuta7",spec,reference,code=0 if count else 3)
    log = call("yuta7","--guided",spec,out,code=0 if count else 3)
    marker = "guided: fallback" if fallback else f"diagonal probes=6 retained={count}"
    assert marker in log, log
    if not count:
        assert not out.exists() and not reference.exists()
        return
    assert len(list(out.iterdir())) == len(list(reference.iterdir())) == count
    for case in out.iterdir():
        verify(case)
        for f in case.iterdir():
            assert f.read_bytes() == (reference/case.name/f.name).read_bytes()


def test(d):
    # Two structurally different implementations under an independently fixed contract.
    assert "violates" not in infer(d/"one", OLD)
    first = d/"one/1"
    assert (first/"Buffer.yuta").read_bytes() == TARGET.read_bytes()
    assert "verified=1" in call("yuta7", first/"Buffer.yuta", d/"new")
    second = d/"new/1"
    assert "v,old)" in OLD.read_text()
    assert (second/"Write.yuta").read_text().count("split(") == 2
    assert "disagreement" not in infer(d/"both", OLD, second/"Write.yuta")
    for i, case in enumerate((first, second)):
        verify(case, TARGET)
        pkg, state = d/f"pkg{i}", d/f"state{i}"
        call("yuta6", "pack", case, pkg)
        call("yuta6", "init", state, 1, 7, 2, 12, 37)
        assert call("yuta6", "run", pkg, state, 1, 7, 2, "retry", 45).splitlines() == [
            "denied spare=45 store-v1 1 7 2 12 37",
            "granted spare=12 store-v1 1 7 3 45 37"]
    # A new process must read the previous implementation's persisted cells.
    resumed = call("yuta6","run",d/"pkg1",d/"state0",1,7,3,"retry",83)
    assert resumed.splitlines() == [
        "denied spare=83 store-v1 1 7 3 45 37",
        "granted spare=45 store-v1 1 7 4 83 37"]
    # A self-consistent law can document a bug. A trusted client must keep its own law.
    assert "Denied violates" in infer(d/"bug", BAD)
    assert "mismatch" in verify(d/"bug/1", TARGET, 1)
    assert "contract mismatch" in call("yuta6", "pack", d/"bug/1", d/"bad", code=1)
    common = d/"common"
    log = infer(common, OLD, BAD, second/"Write.yuta")
    assert "disagreement: Denied" in log and "input 2: Denied violates" in log
    law = common/"1/Buffer.yuta"
    assert law.read_bytes() == (A7/"Weak.yuta").read_bytes()
    assert "verified=6" in call("yuta7", law, d/"weak")
    infer(d/"reversed", BAD, OLD)
    assert law.read_bytes() == (d/"reversed/1/Buffer.yuta").read_bytes()
    # Build every permutation pair independently of yuta7's search.
    def variant(ok, no):
        def body(p):
            a,b,c = p
            return f"pack(Receipt(A),{a},pack(Cells(A),{b},{c}))"
        return OLD.read_text().replace("pack(Receipt(A),v,old)",
            "split(old, whole: Receipt(A), l, r, "+body(no)+")").replace(
                body("lvr"),body(ok),1)
    paths = {}
    descriptions = set()
    for n, (ok,no) in enumerate(product(permutations("vlr"),repeat=2)):
        impl = d/f"x{n}.yuta"
        impl.write_text(variant(ok,no))
        paths[("".join(ok),"".join(no))] = impl
        out = d/f"desc{n}"
        msg = infer(out, impl)
        assert ("Denied violates" in msg) == (no != tuple("vlr"))
        desc = out/"1/Buffer.yuta"
        descriptions.add(desc.read_bytes())
        rebuilt = d/f"regen{n}"
        assert "verified=1" in call("yuta7", desc, rebuilt)
        differential(d,desc,str(n),1,reference=rebuilt)
        verify(rebuilt/"1",desc)
        # Check against the original law, not the reverse tool's own second output.
        verify(rebuilt/"1",TARGET,0 if ok == tuple("lvr") and no == tuple("vlr") else 1)
        infer(d/f"again{n}",rebuilt/"1/Write.yuta")
        assert desc.read_bytes() == (d/f"again{n}/1/Buffer.yuta").read_bytes()
    assert len(descriptions) == 36
    assert "disagreement: Granted" in infer(d/"onlyNo", OLD, paths["vlr","vlr"])
    assert "verified=6" in call("yuta7", d/"onlyNo/1/Buffer.yuta", d/"onlyNoRebuilt")
    assert "no shared" in infer(d/"none",OLD,paths["vlr","lvr"],code=1)
    # A partial property can survive a disagreement on a whole branch.
    def compare(*impl):
        return set(call("yuta7","--compare-store",API,*impl).splitlines()[1:])
    assert compare(OLD,BAD) == {"Granted.spare=l","Granted.left=v","Granted.right=r",
                               "Denied.right=r","Granted.right=Denied.right"}
    # All unary outputs vary, but the two replies are correlated.
    assert compare(paths["vlr","vlr"],paths["lrv","lrv"]) == {
        "Granted."+field+"=Denied."+field for field in ("spare","left","right")}
    assert not compare(*paths.values())
    differential(d,law,"weak",6,reference=d/"weak")
    differential(d,d/"onlyNo/1/Buffer.yuta","onlyno",6,reference=d/"onlyNoRebuilt")
    # An equation comparing BOTH holes is not separable. Applying diagonal
    # tests here would accept every pair, even when only six are equal.
    coupled = d/"coupled.yuta"
    granted = "edit(A,C,Granted,t,v,pack(Cells(A),l,r))"
    text = law.read_text().split("linear h:")[0]
    coupled.write_text(text+"linear h: P("+granted+")): P("+granted.replace("Granted","Denied")+");\n}\n")
    differential(d,coupled,"coupled",6,fallback=True)
    # Repeated input with conflicting demands. Never conflate unknown and zero.
    impossible = d/"conflict.yuta"
    impossible.write_text(TARGET.read_text().replace("edit(A,C,Denied","edit(A,C,Granted"))
    differential(d,impossible,"conflict",0)
    assert "unknown" in call("yuta7","--fuel",0,"--guided",TARGET,d/"low",code=1)
    assert not (d/"low").exists()
    # Actual selector behavior, not spelling, determines which rule is constrained.
    reverse = d/"swap.yuta"
    reverse.write_text(TARGET.read_text().replace("yes(U0)","temp(U0)").replace(
        "no(U0)","yes(U0)").replace("temp(U0)","no(U0)"))
    differential(d,reverse,"swap",1)
    print("Guided search agrees on 36 contracts, both projections, coupled law, conflict and swapped selectors.")
    # Names are not extraction rules. Reject malformed inputs before describing them.
    api, renamed = d/"api",d/"renamed"
    api.write_text(API.read_text().replace("edit(", "transfer("))
    renamed.write_text(OLD.read_text().replace("edit(", "transfer(").replace("old","previous"))
    infer(d/"rename", renamed, api=api)
    assert "transfer(A,C,Denied" in (d/"rename/1/Buffer.yuta").read_text()
    renamed.write_text(OLD.read_text().replace("Impl Write", "Impl Fast"))
    call("yuta7","--infer-store",API,d/"fast",renamed)
    fast = d/"fast/1"
    call("yuta4","Store","Impl.Fast","Proof.Guarantees","--",TARGET,
         fast/"Write.yuta",fast/"Guarantees.yuta")
    renamed.write_text(OLD.read_text().replace("Cells(A),v,r", "Cells(A),v,v"))
    infer(d/"duplicate", renamed, code=1)
    infer(d/"preloaded",OLD,api=TARGET,code=1)
    assert "unknown" in call("yuta7","--fuel",0,"--infer-store",API,d/"fuel",OLD,code=1)
    assert not (d/"fuel").exists()
    print("36 distinct descriptions and round trips; 1 accepted by A6. Both replacements ran.")
    print("Common laws, counterexample, renaming, linearity and budget checks passed.")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        test(Path(tmp))
