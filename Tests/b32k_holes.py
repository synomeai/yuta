"""B3.2k. No Python rule interpreter. Run the Lean prototype, then yuta local."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

BIN = Path(".lake/build/bin")
GEN, VM = BIN / "yuta-gen", BIN / "yuta-old"
PARCEL = Path("Examples/B32J")
TARGET = PARCEL / "Goal.yuta"
PROBE = ["lake", "env", "lean", "--run", "Tests/b32k_run.lean"]


def call(*args, reject=None):
    p = run(args, capture_output=True, text=True, timeout=45)
    if reject is None:
        assert not p.returncode, (args, p.stdout, p.stderr)
    else:
        assert p.returncode == 1 and reject in p.stderr, (args, p.stderr)
    return p.stdout.strip()


def rules(spec, d):
    return spec, d / "Impl.yuta", d / "Proof.yuta"


def main(tmp):
    # Inject a well-typed, independently verified provider before the right one.
    # It has exactly the same signature as seal, but prepends B instead of A.
    text = (PARCEL / "Spec.yuta").read_text()
    extra = """  fn reuse other(linear xs: List(Mark)): Packet;
  law zero : other(Nil) = Sealed(Cons(B, Nil));
  law more : other(Cons(h,t)) = Sealed(Cons(B, Cons(h,t)));
"""
    # Declarations must precede laws.
    text = text.replace("  fn reuse seal", extra.split("  law")[0] + "  fn reuse seal")
    text = text.replace("  law empty", extra[extra.index("  law"):] + "  law empty")
    spec = tmp / "Spec.yuta"
    spec.write_text(text)
    call(GEN, spec, tmp / "provider")
    lib = rules(spec, tmp / "provider")

    def solve(name, goal, library, cert, steps, sample, expected):
        d = tmp / name
        log = call(*PROBE, goal, *library, cert, d, *steps)
        print(name, log)
        if goal != "-":
            assert (d / "Spec.yuta").read_bytes() == goal.read_bytes()
        assert call(VM, "local", d / "Spec.yuta", *library, d, sample) == expected
        return log

    test = ("Nil", "Cons(B, Cons(A, Nil))")
    first = solve("both", TARGET, lib, "-", ["?", "?"], *test)
    assert "accepted=1 selected=[seal, deliver]" in first
    proof = tmp / "both/Proof.yuta"
    solve("impl", TARGET, lib, proof, ["?", "deliver"], *test)
    solve("proof", TARGET, lib, "-", ["seal", "deliver"], *test)
    solve("inferred", "-", lib, "-", ["seal", "deliver"], *test)
    solve("different", "-", lib, "-", ["other", "deliver"], "Nil", "Cons(B, Cons(B, Nil))")
    assert (tmp / "inferred/Spec.yuta").read_text() != (tmp / "different/Spec.yuta").read_text()
    # The same proof cannot authorize changing the operation or provider.
    for target, certificate, ops, msg in [
        (TARGET, proof, ["other","deliver"], "no verified filling"),
        (TARGET, "-", ["other","deliver"], "no verified filling"),
        ("-", "-", ["?", "deliver"], "fix a target"),
        (TARGET, "-", ["?"] * 7, "candidate budget"),
    ]:
        call(*PROBE, target, *lib, certificate, tmp / "bad", *ops, reject=msg)
        assert not (tmp / "bad").exists()

    fmt = rules(Path("Examples/B30/Format.yuta"), Path("Examples/B30/direct"))
    solve("format", Path("Examples/B32/Summary.yuta"), fmt, "-", ["?", "?"],
          "Cons(V1, Cons(Data, Nil))", "Cons(V2, Cons(Data, Nil))")
    cells = rules(Path("Examples/B31/Cells/Spec.yuta"), Path("Examples/B31/Cells"))
    solve("order", Path("Examples/B31/Order.yuta"), cells, "-",
          ["?", "middle", "left", "right", "?", "left"],
          "Quad(High, Low, High, Low)", "Quad(Low, Low, High, High)")


if __name__ == "__main__":
    with TemporaryDirectory() as root:
        main(Path(root))
