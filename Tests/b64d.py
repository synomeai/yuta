"""Representation study: check the yuta adapters, then the emitted B63 definition."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from shutil import copyfile

root = Path(__file__).resolve().parents[1]
ex = root / "Examples/B64D"
cli = root / ".lake/build/bin/yuta-old"
ring = root / "Examples/B63/Ring.yuta"
proof = root / "Examples/B64/Proof.yuta"
lean = ("lake", "env", "lean", "-DwarningAsError=true")


def check(*args, reject=None):
    p = run(args, cwd=root, text=True, capture_output=True, timeout=120)
    out = p.stdout + p.stderr
    if reject:
        assert p.returncode == 1 and reject in out, out
    else:
        assert p.returncode == 0, out
    return out


check(cli, "check", ring)
check(cli, "check", proof.with_name("check.yutap"))
check(cli, "check", ex / "check.yutap")
with TemporaryDirectory() as tmp:
    d = Path(tmp)
    source = (ex / "Representation.yuta").read_text()
    project = d / "check.yutap"
    copyfile(ex / "check.yutap", project)
    for old, new, reject in [
        ("erase keep:", "linear keep:", "Fault.binder"),
        ("actual(s),keep(s,h)", "s,keep(s,h)", "Fault.mismatch"),
        ("linear client:P(m)", "linear client:P(read(s))", "Fault.mismatch"),
        ("model(add(p,i))", "model(p)", "Fault.mismatch"),
        ("model(begin)", "model(add(begin,i))", "unknown name"),
    ]:
        assert source.count(old) == 1, old
        (d / "Representation.yuta").write_text(source.replace(old, new))
        check(cli, "check", project, reject=reject)
    print("B6.4d: yuta witness, transport, induction and five rejected edits")
    generated = check(*lean, "--run", "research/B64/Export.lean",
                      ring, proof, "research/B64/FIFO.lean.in")
    target = d / "Representation.lean"
    study = (root / "research/B64D/Ring.lean.in").read_text()
    study += (root / "research/B65/Exchange.lean.in").read_text()
    target.write_text("import research.B65.Fixed\nimport research.B64D.Representation\n" + generated + study)
    result = check(*lean, target)
    assert "sorryAx" not in result and "depends on axioms" in result, result
    for theorem in ("fixedTrace", "fixedLaws", "interchangeable", "exported", "inventory", "factor", "sameClient",
                    "weak", "wrongOrder", "weakHistory", "wrongHistory"):
        assert f"'B64.{theorem}'" in result, result
    print(result.strip())
