"""Backward synthesis, independent forward replay and finite countermodels."""
from pathlib import Path
from itertools import product
from tempfile import TemporaryDirectory
from subprocess import run
import re
import sys

sys.dont_write_bytecode = True
from b28_cli import expected, render

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "Examples"
G, V = [ROOT / ".lake/build/bin" / name for name in ("yuta-gen", "yuta-old")]
B = EX / "B32"


def check(*args, error=None):
    r = run(args, cwd=tmp, capture_output=True, text=True, timeout=30)
    if error is None:
        assert not r.returncode, (args, r.stderr)
    else:
        assert r.returncode == 1 and not r.stdout and error in r.stderr, (args, r)
    return r.stdout.strip()


def pair(path):
    return path / "Impl.yuta", path / "Proof.yuta"


def library(d):
    return d / "Spec.yuta", *pair(d)


with TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    flip = (B / "Identity.yuta", *library(B / "Flip"))
    recovery = (B / "Summary.yuta", EX / "B30/Format.yuta", *pair(EX / "B30/direct"))
    order = (EX / "B31/Order.yuta", *library(EX / "B31/Cells"))
    derived = check(G, "need-spec", *flip, "flip")
    assert derived == (B / "BeforeFlip.yuta").read_text().strip()
    check(G, B / "BeforeFlip.yuta", tmp / "before")
    for x, y in (("A", "B"), ("B", "A")):
        got = check(V, "verify", B / "BeforeFlip.yuta", *pair(tmp / "before"), "composed", f"One({x})")
        assert got == f"One({y})"
    out = tmp / "double"
    check(G, "backward", *flip, out)
    for f in pair(out):
        assert f.read_bytes() == (B / "DoubleFlip" / f.name).read_bytes()
    for x in ("One(A)", "One(B)"):
        assert check(V, "local", *flip, out, x) == x
    impl, proof = pair(out)
    valid = proof.read_text()
    part = re.search(r"  fn identity [^{]*\{[^}]+\}\n", valid).group(0)
    for bad, msg in [(valid.replace(part, ""), "missing branch"),
                     (valid.replace(part, part + part), "overlapping"),
                     (valid.replace("on One(A)", "on One(v)"), "mixed variable"),
                     (valid.replace("on One(A)", "on One(X)"), "invalid pattern"),
                     (valid.replace("use onA(0)", "use onB(1)"), "does not apply")]:
        proof.write_text(bad)
        check(V, "local", *flip, out, error=msg)
    proof.write_text(valid)
    impl.write_text(impl.read_text().replace("flip(flip(input0))", "flip(input0)"))
    check(V, "local", *flip, out, error="wrong path proof")

    # Each input individually has a solution over flip, but no SINGLE
    # chain implements a constant. Accepting one covered path would be unsound.
    const = tmp / "Constant.yuta"
    const.write_text(flip[0].read_text().replace("law identity : same(One(v)) = One(v);",
        "law a : same(One(A)) = One(A); law b : same(One(B)) = One(A);"))
    check(G, "backward", const, *flip[1:], tmp / "invalid", error="unresolved backward")
    assert not (tmp / "invalid").exists()
    # No prefix can restore a required B after an always-A suffix.
    const.write_text(const.read_text().replace("same(", "reset("))
    check(G, const, tmp / "constant")
    empty = check(G, "need", flip[0], const, *pair(tmp / "constant"), "reset")
    assert "One(A) ->" in empty and "One(B) ->" not in empty
    check(G, "need-spec", flip[0], const, *pair(tmp / "constant"), "reset", error="not a total")
    alternatives = check(G, "need", *recovery, "recover").splitlines()[1:]
    assert len(alternatives) == 20
    assert {s.split(" -> ")[1] for s in alternatives if s.startswith("path0:")} == {
        "Ok(Nil)", "Err(Missing, Nil)", "Err(Unknown, Nil)", "Err(Truncated, Nil)"}
    check(G, "need-spec", *recovery, "recover", error="not a total disjoint")
    check(G, "need", *recovery, "upgrade", error="incompatible suffix")
    check(G, "backward", *recovery, tmp / "fixed", "recover")
    check(G, "backward", *recovery, tmp / "auto")
    assert pair(tmp / "fixed")[0].read_bytes() == pair(tmp / "auto")[0].read_bytes()
    for n in range(4):
        for xs in product(("V1", "V2", "Data"), repeat=n):
            assert check(V, "local", *recovery, tmp / "auto", render(xs)) == expected(xs)[1]
    # Permutation is independent of order. Check the derived disjunction
    # over three ranks, including ties, against direct suffix execution.
    before = check(G, "need", *order, "middle", "left")
    assert before.endswith("permutation and ((x0 <= x1 or x0 <= x2) and (x1 <= x3 and x2 <= x3))")
    stronger_misses = 0
    for row in product(range(3), repeat=4):
        a, b, c, d = row
        ys = list(row)
        for i in (1, 0):
            ys[i:i+2] = sorted(ys[i:i+2])
        good = ys == sorted(row)
        assert good == ((a <= b or a <= c) and b <= d and c <= d)
        stronger_misses += int(good and not (a <= b and a <= c))
    assert stronger_misses > 0
    check(G, "need", *order, "clear", error="unresolved local permutation")
    check(G, "backward", *order, tmp / "sorted", "middle", "left")
    check(G, "backward", *order, tmp / "free")
    for d in (tmp / "sorted", tmp / "free"):
        assert pair(d)[1].read_text().count("compare ") == 6
        for row in product(("Low", "High"), repeat=4):
            text = "Quad(" + ", ".join(row) + ")"
            assert check(V, "local", *order, d, text) == "Quad(" + ", ".join(sorted(row, reverse=True)) + ")"
    print(f"Backward: split replay, 20 alternatives, 40 lists, 32 row runs, 81 conditions, {stronger_misses} overconstraints")
