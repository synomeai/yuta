"""Representation study: check the Lean transport on the emitted B63 definition."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
cli = root / ".lake/build/bin/yuta-old"
ring = root / "Examples/B63/Ring.yuta"
proof = root / "Examples/B64/Proof.yuta"
lean = ("lake", "env", "lean", "-DwarningAsError=true")


def check(*args):
    p = run(args, cwd=root, text=True, capture_output=True, timeout=120)
    out = p.stdout + p.stderr
    assert p.returncode == 0, out
    return out


check(cli, "check", ring)
with TemporaryDirectory() as tmp:
    d = Path(tmp)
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
