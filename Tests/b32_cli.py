"""Integration through the receiver, symbolic composer, generator and VM."""
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

sys.dont_write_bytecode = True
from b28_cli import expected, render

ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / "Examples/B30"
SPEC = BASE / "Format.yuta"
SUMMARY = ROOT / "Examples/B32/Summary.yuta"
VM = ROOT / ".lake/build/bin/yuta-old"
GEN = ROOT / ".lake/build/bin/yuta-gen"


def check(*cmd, error=None):
    p = run(cmd, cwd=tmp, capture_output=True, text=True)
    if error is None:
        assert p.returncode == 0, (cmd, p.stderr)
    else:
        assert p.returncode == 1 and error in p.stderr and not p.stdout, (cmd, p)
    return p.stdout


def files(folder):
    return folder / "Impl.yuta", folder / "Proof.yuta"


def compose(spec, folder, *chain, error=None):
    return check(VM, "compose", spec, *files(folder), *chain, error=error)


def evaluate(spec, folder, fn, x):
    return check(VM, "verify", spec, *files(folder), fn, x).strip()


with TemporaryDirectory() as path:
    tmp = Path(path)
    direct = BASE / "direct"
    forward = ("upgrade", "recover")
    summary = SUMMARY.read_text()
    for provider in (direct, BASE / "rebuild"):
        assert compose(SPEC, provider, *forward) == summary
        assert compose(SPEC, provider, *forward, *forward) == summary
    compose(SPEC, direct, "upgrade", "upgrade", error="incompatible input")
    compose(SPEC, direct, "upgrade", "unknown", error="unknown operation")
    compose(SPEC, direct, "recover", error="at least two")
    check(VM, "compose", SPEC, files(direct)[0], files(BASE / "rebuild")[1],
          *forward, error="wrong proof provider")

    # The right pattern specializes an unknown list returned by recover.
    reverse = compose(SPEC, direct, *reversed(forward))
    assert reverse.count("law path") == 20
    rev = tmp / "Reverse.yuta"
    rev.write_text(reverse)
    check(GEN, rev, tmp / "reverse")
    check(GEN, SUMMARY, tmp / "forward")
    count = 0
    for size in range(4):
        for row in product(("V1", "V2", "Data"), repeat=size):
            text = render(row)
            middle = evaluate(SPEC, direct, "upgrade", text)
            out = evaluate(SPEC, direct, "recover", middle)
            assert out == expected(row)[1] == evaluate(SUMMARY, tmp / "forward", "composed", text)
            for value in (f"Ok({text})", f"Err(Unknown, {text})"):
                assert evaluate(rev, tmp / "reverse", "composed", value) == middle
            count += 1

    # Two locally verified alternative contracts. A summary cannot detect
    # a difference that recover deliberately removes from the observation.
    for name, orig, new in [
        ("header", "Err(Unknown, Cons(h, rest))", "Err(Unknown, Cons(V1, rest))"),
        ("reason", "Err(Missing, Nil)", "Err(Truncated, Nil)"),
        ("alpha", "original", "v0"),
    ]:
        s = tmp / (name + ".yuta")
        s.write_text(SPEC.read_text().replace(orig, new))
        check(GEN, s, tmp / name)
        got = compose(s, tmp / name, *forward)
        if name == "header":
            assert "composed(Cons(Data, v0)) = Cons(V1, v0)" in got
        else:
            assert got == summary
        if name != "alpha":
            compose(SPEC, tmp / name, *forward, error="violates law")

    # Both sides bind v0 and v1, in different orders. Sequential string
    # replacement would capture one of them. Only simultaneous substitution works.
    pair = tmp / "Pair.yuta"
    pair.write_text("""Spec Pair {
      inductive Bit { A; B; }
      inductive Box { Two(Bit, Bit); }
      fn reuse swap(linear x: Box): Box;
      law flip : swap(Two(v0, v1)) = Two(v1, v0);
    }""")
    check(GEN, pair, tmp / "pair")
    assert "composed(Two(v0, v1)) = Two(v0, v1)" in compose(pair, tmp / "pair", "swap", "swap")
    cells = ROOT / "Examples/B31/Cells"
    order = compose(cells / "Spec.yuta", cells, "left", "middle", "left", "right", "middle", "left")
    assert order.count("law path") == 16
    for bits in product(("Low", "High"), repeat=4):
        ordered = sorted(bits, key=lambda bit: bit == "High")
        assert f"composed(Quad({', '.join(bits)})) = Quad({', '.join(ordered)})" in order
    print(f"B3.2a: {count} forward, {2*count} reverse comparisons, masks and capture passed")
