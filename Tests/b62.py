"""Production CLI, proof reuse and fail-closed checks for Batch."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
cli = root / ".lake/build/bin/yuta-old"
ring = root / "Examples/B62/Ring.yuta"
light = root / "Examples/B62/Light.yuta"
src = ring.read_text()


def check(*args, want=None, reject=None):
    p = subprocess.run([cli, *args], cwd=root, text=True, capture_output=True, timeout=30)
    if reject:
        assert p.returncode == 1 and reject in p.stderr, p
    else:
        assert p.returncode == 0, p
        if want is not None:
            assert p.stdout.strip() == want, p


check("check", ring)
check("build", ring)
check("run", ring, "run", "Batch(Empty0,Push(A),Pop)", want="Batch(Empty1, Stored, Taken(A))")
check("run", ring, "run", "Batch(Empty0,Push(A),Push(B),Push(C),Pop,Push(C),Pop,Pop,Pop)",
      want="Batch(Empty1, Stored, Stored, Busy(C), Taken(A), Stored, Taken(B), Taken(C), Vacant)")
check("run", ring, "retry", "Batch(Full0(A,B),Push(C))",
      want="Batch(Full1(C, B), Handled(Busy), Taken(A), Stored)")
check("run", ring, "retry", "Batch(One0(A),Push(C))", want="Batch(Full0(A, C), Stored)")
check("run", ring, "run", "Batch(Full1(B,A))", want="Batch(Full1(B, A))")
check("run", ring, "step", "Pop(Full1(B,A))", want="Taken(One0(B), A)")
check("run", light, "Batch(Off,Read,Toggle,Read)", want="Batch(On, Dark, Changed, Lit)")
check("run", ring, "Batch(Empty0)", reject="select a batch function")
for x, why in [("Batch(A,Pop)", "unknown constructor"),
               ("Batch(Empty0,Push(Empty1))", "unknown constructor"),
               ("Batch(Empty0,Push)", "wrong arity"),
               ("Batch(Empty0,Pop,Unknown)", "unknown constructor"),
               ("Batch(Empty0,Pop(A))", "wrong arity")]:
    check("run", ring, "run", x, reject=why)

with TemporaryDirectory() as tmp:
    d = Path(tmp)
    bad = d / "Bad.yuta"
    for old, new, reason in [
        ("Pop, Push(y)", "Pop", "exactly once"),
        ("Pop, Push(y)", "Push(y), Push(y)", "exactly once"),
        ("Push(y)", "Push(z)", "incompatible payload"),
        ("Busy(y)", "Busy", "wrong response arity"),
        ("Busy(y)", "Lost(y)", "unknown constructor"),
        ("thread(xs, step)", "thread(xs, take)", "unknown"),
        ("thread(xs, step)", "thread(other, step)", "missing thread input"),
        ("Batch(Result)", "Batch(Request)", "incompatible batch"),
        ("Pop, Push(y)", "Pop, Push(y)), on(Busy(z), Push(z)", "duplicate"),
    ]:
        assert old in src
        bad.write_text(src.replace(old, new, 1))
        check("check", bad, reject=reason)
    # Exactly the original stage bundle, before lifting. No claim that
    # the laws for a single call prove the new sequence contract.
    base = src.split("  fn run(xs)")[0].split("Impl Slots")[1]
    impl = d / "Impl.yuta"
    impl.write_text("Impl Slots" + base.rstrip() + "\n}\n")
    assert impl.read_text() == (root / "Examples/B61/Impl.yuta").read_text()
    check("verify", "Examples/B60/Spec.yuta", impl, want="verified Spec.RingTwo Impl.Slots")
    proj = d / "Ring.yutap"
    (d / "Ring.yuta").write_text(src)
    proj.write_text("source Ring.yuta\ntarget RingTwo Impl.Slots\nentry retry input\n")
    check("run", proj, "Batch(Full1(C,B),Push(A))",
          want="Batch(Full0(C, A), Handled(Busy), Taken(B), Stored)")
print("B6.2 CLI and stage laws passed")
