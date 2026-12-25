"""Compare checked fold replay with induction on the separately emitted definition."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
src = (root / "Examples/B63/Ring.yuta").read_text()
cli = root / ".lake/build/bin/yuta-old"
lean = ("lake", "env", "lean", "-DwarningAsError=true")
study = root / "research/B64C"


def check(*args, reject=None):
    p = run(args, cwd=root, text=True, capture_output=True, timeout=90)
    out = p.stdout + p.stderr
    if reject is None:
        assert p.returncode == 0, out
    else:
        assert p.returncode != 0 and reject in out, out
    return out


def definitions(path):
    return check(*lean, "--run", "research/B64/Export.lean", "--definitions", path)


step = "Ring(i,S(j),b,S(e),q,w,h)"
proof = (study / "Counters.lean.in").read_text()
with TemporaryDirectory() as temp:
    path = Path(temp) / "Ring.yuta"
    target = Path(temp) / "Check.lean"
    for name, old, new, reject in [
        ("original", "", "", None),
        ("zero fields exchanged", step, "Ring(b,S(j),i,S(e),q,w,h)", None),
        ("wrong base", "Ring(Z,Z,Z,S(Z),Empty", "Ring(Z,Z,Z,Z,Empty", "One/e"),
        ("position", step, "Ring(S(i),S(j),b,S(e),q,w,h)", "More/i"),
        ("right span", step, "Ring(i,j,b,S(e),q,w,h)", "More/j"),
        ("left free", step, "Ring(i,S(j),S(b),S(e),q,w,h)", "More/b"),
        ("right free", step, "Ring(i,S(j),b,e,q,w,h)", "More/e"),
        ("late failure", step, "Ring(j,S(i),b,S(e),q,w,h)", "More/i"),
    ]:
        assert not old or src.count(old) == 1
        path.write_text(src.replace(old, new, 1))
        check(cli, "check", path)
        check(*lean, "--run", study / "Replay.lean", path, reject=reject)
        if not reject:
            target.write_text(definitions(path) + proof)
            out = check(*lean, target)
            assert "sorryAx" not in out and "Counters.consequences" in out, out
        if name == "late failure":
            target.write_text(definitions(path) + proof.split("-- This proof")[0] + """
example : valid 1 (init cOne) := ⟨rfl,rfl,rfl,rfl⟩
example : valid 2 (init (cMore cOne)) := ⟨rfl,rfl,rfl,rfl⟩
example : ¬ valid 3 (init (cMore (cMore cOne))) := by
  intro h
  have impossible : 1 = 0 := h.1
  contradiction
end Counters
end B64
""")
            check(*lean, target)
        print(name, reject or "proved", flush=True)
