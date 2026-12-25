"""Check imports and contextual obligations via the shipping verifier."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
cli = root / ".lake/build/bin/yuta-old"
source = root / "Examples/Library"
tree = root / "Examples/B64/Tree.yuta"


def check(*args, error=None):
    p = run([cli, *args], cwd=root, text=True, capture_output=True, timeout=40)
    if error is None:
        assert p.returncode == 0 and not p.stderr, p
    else:
        assert p.returncode == 1 and not p.stdout and error in p.stderr, p
    return p.stdout.strip()


with TemporaryDirectory() as work:
    folder = Path(work)
    spec, lib, proof = [folder / n for n in ("Traversal.yuta", "Measures.yuta", "Proof.yuta")]
    original, rules, steps = [(source / p.name).read_text() for p in (spec, lib, proof)]
    spec.write_text(original)
    proof.write_text(steps)
    verify = ("verify", spec, tree, proof, "copy", "Leaf(Blue)")
    check(*verify, error="Measures.yuta")
    lib.write_text(rules)
    assert check(*verify) == "Done(Leaf(Blue))"
    for element in ("Nat", "Item"):
        spec.write_text(original.replace("Sequence,Item", "Sequence," + element))
        assert check(*verify) == "Done(Leaf(Blue))"
    direct = folder / "DirectProof.yuta"
    direct.write_text(steps.replace("Impl.Rebuild", "Impl.Direct").replace("inductionEq", "reflexive"))
    assert "verified" in check("exchange", spec, tree, root / "Examples/P1/Direct.yuta",
                               "--proofs", proof, direct)
    for file, old, new, reason in [
        (spec, "use(Peano);", "use(Peano); use(Peano);", "duplicate library"),
        (spec, "Measures,Nat", "Measures,Nat,Nat", "library signature"),
        (spec, "Measures,Nat", "Measures,x", "parameter capture"),
        (lib, "Library Measures", "Library Other", "library signature"),
        (lib, "define(increment,args(x(N)),N,plus(x,oneN));", "prove(paired,auto);", "unsupported library"),
        (lib, "exact(addZero(x))", "exact(neutral(x))", "unproved premise"),
        (lib, "exact(addZero(x))", "exact(addZero(increment(x)))", "type mismatch"),
        (lib, "auto(neutral(x))", "auto", "unresolved obligation"),
        (lib, "neutral(a),rewriteZero(b)", "neutral(a),rewriteZero(a)", "type mismatch"),
        (proof, "solved(x)", "solved(oneN)", "type mismatch"),
    ]:
        text = file.read_text()
        assert old in text
        file.write_text(text.replace(old, new))
        check(*verify, error=reason)
        file.write_text(text)
    # Both components have the requested type. Together they spend a twice and b never.
    lib.write_text(rules.replace("zeroN,b),b", "zeroN,a),a").replace("rewriteZero(b)", "rewriteZero(a)"))
    check(*verify, error="binder usage")
    lib.write_text(rules.replace("neutral", "identityRule").replace("solved", "solutionRule"))
    proof.write_text(steps.replace("solved", "solutionRule"))
    assert check(*verify) == "Done(Leaf(Blue))"
    print("Library imports, renamed lemmas, exchange, search and joint demands passed")
