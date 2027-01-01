"""Exercise the packaged CLI without a Lean installation on PATH or a user cache."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
BASE = ("Jobs/Payload.yuta", "Spec.yuta", "History.yuta", "Jobs/Receipt.yuta")
CALL = ("--", "first", "Normal(Build)", "Urgent(Ship)")
ANSWER = "Got(Rejected(Stored(Nil), Urgent(Ship)), Normal(Build))"


def test(pkg, home):
    def call(*args, error=None, stdin=""):
        p = subprocess.run(["./yuta", *args], cwd=pkg, env={"HOME": str(home), "PATH": ""},
                           text=True, input=stdin, capture_output=True, timeout=180)
        if error is None:
            assert p.returncode == 0 and not p.stderr, p
            return p.stdout.strip()
        assert p.returncode == 1 and not p.stdout and error in p.stderr, p
        return p.stderr

    assert "yuta [--closed] FILE.yuta ... [-- FUNCTION" in call("--help")
    assert call(*BASE).startswith("checked, open:")
    assert call(*BASE, "Rotation.yuta", *CALL) == ANSWER
    why = call("--closed", *BASE, "Rotation.yuta", *CALL, error="open declaration")
    for law in ("starts", "saves", "refuses", "reads", "misses"):
        assert f"Bounded.{law}" in why, why
    call("--closed", *BASE, "Line.yuta", "Halves.yuta", error="choose one")
    for part in (("Line.yuta",), ("Halves.yuta",), ("Rotation.yuta", "Proof.yuta")):
        assert call("--closed", *BASE, *part) == "checked"
        assert call("--closed", *BASE, *part, *CALL) == ANSWER

    # Even unused declarations count, before consuming or printing a batch.
    (pkg / "Extra.yuta").write_text("Spec Extra { data Bit { O; I; } law false: O == I; }")
    call("--closed", *BASE, "Line.yuta", "Extra.yuta", "--", "first", "-",
         stdin="Normal(Build)\tUrgent(Ship)\n", error="Extra.false")

    # Kernel closure alone misses generic declarations and unselected alternatives.
    (pkg / "Open.yuta").write_text("Spec S { data D[A]; }")
    assert call("Open.yuta") == "checked, open: S.D"
    call("--closed", "Open.yuta", error="open declaration S.D")
    (pkg / "Choices.yuta").write_text("""Spec S { data B { L; H; } }
        Spec I -> S { fn answer: B { H } }
        Spec J -> S { fn answer: B { L } }""")
    assert "S can be I or J" in call("Choices.yuta")
    call("--closed", "Choices.yuta", error="S can be I or J")
    call("--closed", *BASE, "Line.yuta", "Choices.yuta", *CALL, error="S can be I or J")

    # The proposed implementation and proofs must work as ordinary source files.
    generated = call("fill", "Jobs/Payload.yuta", "Spec.yuta")
    (pkg / "Generated.yuta").write_text(generated)
    assert call("--closed", *BASE, "Generated.yuta", *CALL) == ANSWER


if __name__ == "__main__":
    with TemporaryDirectory() as d:
        pkg, home = Path(d) / "standalone example", Path(d) / "home"
        home.mkdir()
        subprocess.run(["sh", ROOT / "Examples/Bounded/package.sh", pkg], check=True)
        test(pkg, home)
    print("Bounded: three implementations and a generated one verified, incomplete programs refused")
