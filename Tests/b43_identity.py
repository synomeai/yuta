"""B4.3a. Compare accepted programs, rejected edits and hole assignments via the real CLI."""
from itertools import product
from pathlib import Path
import json
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "Examples"
BIN = ROOT / ".lake/build/bin/yuta-old"
QUEUE = EX / "B43/Queue"


def swap_lines(src, a, b):
    lines = src.splitlines(keepends=True)
    i, j = (next(i for i, line in enumerate(lines) if key in line) for key in (a, b))
    lines[i], lines[j] = lines[j], lines[i]
    return "".join(lines)


def reverse_functions(src):
    i = src.index("  fn ")
    return src[:i] + "  fn " + "  fn ".join(reversed(src[i:-2].split("  fn ")[1:])) + "}\n"


def check(cmd, rc=0):
    p = subprocess.run(cmd, text=True, capture_output=True, timeout=30)
    assert p.returncode == rc, (cmd, p.returncode, p.stderr, p.stdout)
    return p.stdout.strip()


def main(tmp):
    spec, impl, proof = (tmp / (kind + ".yuta") for kind in ("Spec", "Impl", "Proof"))

    def verify(s, i, p, *args, rc=0):
        for path, src in zip((spec, impl, proof), (s, i, p)):
            path.write_text(src)
        return check([BIN, "verify", spec, impl, proof, *args], rc)

    s = (QUEUE / "Spec.yuta").read_text()
    i = (QUEUE / "Preview/Impl.yuta").read_text()
    p = (QUEUE / "Preview/Proof.yuta").read_text()
    # Change each scope independently. One permutation would collapse under
    # sequential replacement. Another collides with a law variable only.
    for laws, arms, proofs, (x, y) in product(
            (s, swap_lines(s, "law accept", "law refuse")),
            (i, swap_lines(i, "Empty(", "Full(")), (p, reverse_functions(p)),
            [("held", "rejected"), ("incoming", "current"), ("current", "incoming")]):
        code = arms.replace("current, incoming", f"{x}, {y}")
        assert verify(laws, code, proofs, "offer", "Full(P0, P1)") == "Busy(P0, P1)"
        verify(laws, code.replace(f"Busy({x}, {y})", f"Busy({y}, {x})"), proofs, rc=1)

    verify(s.replace("current", "prior"), i.replace("req", "prior"), p)
    verify(s, i, p.replace("incoming", "renamed"))
    for bad in (p.replace("fn refuse", "fn accept"), p.replace("fields Full", "whole Full"),
                p.replace("current, incoming", "current, current"),
                p.replace("current, incoming", "current, P0"),
                p.replace("fields Empty(incoming);", ""), p.replace("Impl.SingleSlot", "Impl.Other")):
        verify(s, i, bad, rc=1)
    for bad in (i.replace("Full(current, incoming)", "Full(current, current)"),
                i.replace("current", "req"), i.replace("Busy(current, incoming)", "Busy(current, current)"),
                i.replace("Full(current, incoming)", "Full(_, incoming)")):
        verify(s, bad, p, rc=1)

    # Draft fields are local. The emitted certificate remains in the law's scope.
    spec.write_text(s)
    draft = swap_lines((QUEUE / "Draft.yuta").read_text(), "Empty(", "Full(")
    impl.write_text(draft.replace("current, incoming", "held, rejected"))
    out = tmp / "proposal"
    result = json.loads(check([sys.executable, "-B", ROOT / "Tools/b43.py", spec, impl, out,
                               "--yuta", BIN, "--set", "?kept", "held"]))
    assert result["terms"] == {"?kept": "held", "?returned": "rejected"}
    assert "fields Full(current, incoming);" in (out / "Proof.yuta").read_text()
    check([BIN, "goals", spec, impl, "--set", "?kept", "current"], 1)

    # Nested constructors, independent type declarations, guarded steps and
    # a hidden field called rest in the law, also the argument in the code.
    fmt = EX / "B30"
    s = swap_lines((fmt / "Format.yuta").read_text(), "inductive Byte", "inductive Reason")
    s = swap_lines(s, "fn reuse upgrade", "fn reuse recover")
    i = reverse_functions((fmt / "direct/Impl.yuta").read_text()).replace("source0", "rest")
    i = swap_lines(i, "Cons(V2, _)", "Cons(V1, Cons(x, tail))").replace("x, tail", "byte, more")
    p = swap_lines((fmt / "direct/Proof.yuta").read_text(), "whole Cons(V2", "whole Cons(Data")
    assert verify(s, i, p, "upgrade", "Cons(Data, Nil)") == "Err(Unknown, Cons(Data, Nil))"
    assert verify(s, i, p, "upgrade", "Cons(V1, Cons(Data, Nil))") == "Ok(Cons(V2, Cons(Data, Nil)))"
    verify(s, i, p.replace("whole Cons(Data", "whole Cons(V2"), rc=1)
    impl.write_text(i.replace("Err(Unknown, rest)", "Err(Unknown, ?keep)", 1))
    goal = json.loads(check([BIN, "goals", spec, impl], 3))
    assert "#" not in json.dumps(goal)
    assert goal["groups"][0]["rows"][0]["terms"] == {"?keep": "rest"}
    print("B4.3a: 24 permutations + 24 reversed outputs, scopes, certificates, drafts and guards passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp))
