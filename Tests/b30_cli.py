"""Separate-process replay, counterexamples and bounded integration checks."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from itertools import product
import sys

sys.dont_write_bytecode = True
from b28_cli import expected, render

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "Examples/B30"
BIN = ROOT / ".lake/build/bin"


def check(*args, error=None):
    p = run(args, capture_output=True, text=True, cwd=work)
    if error is None:
        assert p.returncode == 0, (args, p.stderr)
    else:
        assert p.returncode == 1 and error in p.stderr, (args, p.stderr, error)
    return p.stdout.strip()


with TemporaryDirectory() as temp:
    work = Path(temp)
    spec = work / "Spec.yuta"
    src = (EX / "Format.yuta").read_text()
    spec.write_text(src)
    gen = BIN / "yuta-gen"
    verify = (BIN / "yuta-old", "verify", spec)
    for mode in ["direct", "rebuild"]:
        dst = work / mode
        check(gen, spec, dst, *([] if mode == "direct" else [mode]))
        check(gen, spec, dst, error="already exists")
        impl, proof = dst / "Impl.yuta", dst / "Proof.yuta"
        for path in (impl, proof):
            assert path.read_bytes() == (EX / mode / path.name).read_bytes()
        check(*verify, impl, proof)
        for n in range(4):
            for xs in product(("V1", "V2", "Data"), repeat=n):
                result = check(*verify, impl, proof, "upgrade", render(xs))
                want, recovered = expected(xs)
                assert result == want
                assert check(*verify, impl, proof, "recover", result) == recovered

    # Each mutant still passes ordinary linear type checking.
    raw = work / "Raw.yuta"
    header = src[:src.index("  law missing")] + "}\n"
    code, cert = impl.read_text(), proof.read_text()
    check(*verify, impl, work / "direct/Proof.yuta", error="wrong proof provider")
    proof.write_text((work / "direct/Proof.yuta").read_text().replace("Impl.Direct", "Impl.Rebuild"))
    check(*verify, impl, proof, error="linear binding")
    proof.write_text(cert.replace("    fields Cons(Data, rest);", ""))
    check(*verify, impl, proof, error="incomplete proof")
    proof.write_text(cert)
    for old, new in [
        ("Err(Unknown, Cons(Data, rest))", "Err(Unknown, Cons(V1, rest))"),
        ("Err(Missing, Nil)", "Err(Truncated, Nil)"),
        ("Ok(Cons(V2, Cons(x, tail)))", "Err(Unknown, Cons(V1, Cons(x, tail)))"),
        ("Ok(Cons(V2, Cons(x, tail)))", "Ok(Cons(V1, Cons(x, tail)))"),
    ]:
        bad = code.replace(old, new)
        assert bad != code
        raw.write_text(header + bad)
        check(BIN / "yuta-old", "check", raw)
        impl.write_text(bad)
        check(*verify, impl, proof, error="violates law")
    impl.write_text(code)
    spec.write_text(src.replace("Err(Missing, Nil)", "Err(Unknown, Nil)"))
    check(*verify, impl, proof, error="violates law")
    for bad, msg in [
        (src.replace("when h != V1", "when h != Invalid"), "unknown guard"),
        (src.replace("Cons(V2, Cons(x, tail))", "Cons(V2, Nil)"), "unresolved linear field"),
        (src.replace("Err(Missing, Nil)", "Err(Missing, nope)"), "unknown field"),
        (src.replace("law truncated", "law unknown"), "duplicate law"),
        ("\n".join(l for l in src.splitlines() if "law success" not in l), "missing branch"),
        (src.replace("law accepted", "law clash : upgrade(Nil) = Err(Unknown, Nil); law accepted"),
         "overlapping"),
    ]:
        spec.write_text(bad)
        check(gen, spec, work / "invalid", error=msg)
        assert not (work / "invalid").exists()

    spec.write_text("""Spec Switch {
      inductive Light { Red; Green; }
      fn reuse toggle(linear t: Light): Light;
      law stop : toggle(Green) = Red;
      law go : toggle(Red) = Green;
    }""")
    check(gen, spec, work / "switch")
    assert check(*verify, work / "switch/Impl.yuta", work / "switch/Proof.yuta",
                 "toggle", "Red") == "Green"
    print("B3.0: 2 providers, 160 evaluations, negative checks and independent Switch passed")
