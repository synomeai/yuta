"""Replay the B64 research proof against the actual B63 source, then attack it."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from shutil import copyfile

root = Path(__file__).resolve().parents[1]
cli = root / ".lake/build/bin/yuta-old"
ring = root / "Examples/B63/Ring.yuta"
example = root / "Examples/B64"
study = root / "research/B64"


def check(*args, fail=False):
    p = run(args, cwd=root, text=True, capture_output=True, timeout=90)
    out = p.stdout + p.stderr
    assert p.returncode == int(fail), (args, out)
    return out


def replay(source, proof, target, fail=False):
    check(cli, "check", source)
    check(cli, "check", proof.with_name("check.yutap"))
    generated = check("lake", "env", "lean", "--run", study / "Export.lean",
                      source, proof, study / "FIFO.lean.in")
    target.write_text(generated)
    result = check("lake", "env", "lean", "-DwarningAsError=true", target, fail=fail)
    if fail:
        # A valid definition must fail in a proof, not the source translation.
        lines = generated.splitlines()
        errors = [int(x.split(".lean:")[1].split(":")[0])
                  for x in result.splitlines() if ".lean:" in x and "error:" in x]
        assert errors and min(errors) >= lines.index("theorem one : Initial cOne := rfl") + 1, result
    else:
        assert result.strip() == ("'B64.simulation' depends on axioms: "
                                  "[propext, Classical.choice, Quot.sound]"), result
        print(result.strip(), flush=True)


with TemporaryDirectory() as tmp:
    d = Path(tmp)
    proof = example / "Proof.yuta"
    target = d / "Simulation.lean"
    replay(ring, proof, target)
    src = ring.read_text()
    bad = d / "Bad.yuta"
    for name, old, new in [
        ("reverse", "First(Snoc(t,x),y)", "First(Snoc(t,y),x)"),
        ("false success", "w,Miss(h)", "w,Saved(h)"),
        ("advance without storing", "Snoc(q,x),w,Saved(h)", "q,w,Saved(Refused(h,x))"),
        ("wrap", "S(b),w,t,Read", "S(b),t,w,Read"),
        ("capacity", "i,S(j),b,S(e),q,w,h", "i,S(j),b,e,q,w,h"),
    ]:
        assert old in src
        bad.write_text(src.replace(old, new))
        replay(bad, proof, target, fail=True)
        print("rejected", name, flush=True)
    copyfile(example / "check.yutap", d / "check.yutap")
    (d / "Proof.yuta").write_text(proof.read_text().replace("capRec(one,more)", "capRec(more,one)"))
    check(cli, "check", d / "check.yutap", fail=True)
    # Probe a recursive law directly in the ordinary Rows verifier.
    spec, impl = src.split("Impl Rotation")
    spec = spec.split("  fn reuse run")[0] + """  law base : init(One) = Ring(Z,Z,Z,S(Z),Empty,Empty,Nil);
  law next : init(More(n)) = init(More(n));
}
"""
    (d / "Spec.yuta").write_text(spec)
    (d / "Impl.yuta").write_text("Impl Rotation" + impl.replace(
        "fn run(xs)", "fn reuse run(linear xs: Script(Page)): Phase"))
    assert "unknown field or incorrect constructor init" in check(
        cli, "verify", d / "Spec.yuta", d / "Impl.yuta", fail=True)
    print("proof mutation rejected, recursive RHS limitation reproduced")
