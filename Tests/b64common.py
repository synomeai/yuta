"""Check one shared yuta induction term and its two concrete Lean instances."""
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
study = root / "research/B64Common"
cli = root / ".lake/build/bin/yuta-old"
source = root / "Examples/B63/Ring.yuta"
export = root / "research/B64/Export.lean"
lean = ("lake", "env", "lean")


def check(*args, fail=False):
    p = run(args, cwd=root, text=True, capture_output=True, timeout=90)
    out = p.stdout + p.stderr
    assert p.returncode == int(fail), (args, out)
    return out


check(cli, "check", study / "check.yutap")
term = check(*lean, "--run", study / "ReadProof.lean", study / "Agree.yuta").strip()
template = (study / "Common.lean.in").read_text()
assert template.count("__YUTA_PROOF__") == 1
library = template.replace("__YUTA_PROOF__", term)
assert "sorry" not in library
with TemporaryDirectory() as tmp:
    d = Path(tmp)
    target = d / "Check.lean"
    changed = d / "Ring.yuta"
    src = source.read_text()
    for name, old, new, broken in [
        ("original", "", "", []),
        ("wrong history", "i,S(j),b,S(e),q,w,h", "i,S(j),b,S(e),q,w,Miss(h)", ["entire"]),
        ("last instead of first", "First(Snoc(t,x),y)", "First(Snoc(t,y),x)", ["order"]),
        ("missed right increment", "i,S(j),b,S(e),q,w,h", "i,j,b,S(e),q,w,h", ["arithmetic","entire"]),
        ("missed free increment", "i,S(j),b,S(e),q,w,h", "i,S(j),b,e,q,w,h",
         ["arithmetic", "entire", "weakCapacity"]),
    ]:
        assert not old or src.count(old) == 1
        changed.write_text(src.replace(old, new, 1))
        check(cli, "check", changed)
        defs = check(*lean, "--run", export, "--definitions", changed)
        full = defs + library
        target.write_text(full)
        out = check(*lean, "-DwarningAsError=true", target, fail=bool(broken))
        if not broken:
            assert out.count("depends on axioms") == 3 and "sorryAx" not in out, out
            print(out.strip())
        errors = [int(line.split(".lean:")[1].split(":")[0]) for line in out.splitlines()
                  if ".lean:" in line and "error" in line]
        def in_proof(line, thm):
            start = full.index("theorem " + thm + " :")
            end = full.index("\n\n", start)
            return full.count("\n", 0, start) < line <= full.count("\n", 0, end) + 1
        assert all(any(in_proof(i, t) for t in broken) for i in errors), out
        assert all(any(in_proof(i, t) for i in errors) for t in broken), out
        print(name, "failed obligations", broken, flush=True)

    copyfile(study / "check.yutap", d / "check.yutap")
    proof = (study / "Agree.yuta").read_text()
    for old, new, error in [
        ("x,ih),right", "x,base),right", "Fault.mismatch"),
        ("reuse congr: pi many", "linear congr: pi once", "Fault.capture"),
    ]:
        assert proof.count(old) == 1
        (d / "Agree.yuta").write_text(proof.replace(old, new))
        out = check(cli, "check", d / "check.yutap", fail=True)
        assert error in out, out
        print("proof rejected:", error)
