"""Independent raw-sequence baseline and recipient checks for B3.1."""
from itertools import product
from pathlib import Path
from shutil import copytree
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "Examples/B31"
BIN = ROOT / ".lake/build/bin"
GEN, VERIFY = BIN / "yuta-gen", BIN / "yuta-old"
LIB = EX / "Cells"
STRONG, WEAK = EX / "Order.yuta", EX / "Weak.yuta"


def check(*args, error=None):
    p = run(args, capture_output=True, text=True, cwd=tmp)
    if error is None:
        assert p.returncode == 0, (args, p.stderr)
    else:
        assert p.returncode == 1 and error in p.stderr, (args, error, p.stderr)
    return p.stdout.strip()


def render(xs):
    return "Quad(" + ", ".join(("Low", "High")[x] for x in xs) + ")"


def baseline(seq, row):
    result = list(row)
    for i in seq:
        result[i:i+2] = sorted(result[i:i+2])
    return result


inputs = list(product(range(2), repeat=4))
tried = 0
for depth in range(7):
    for sequence in product(range(3), repeat=depth):
        tried += 1
        if all(baseline(sequence, row) == sorted(row) for row in inputs):
            break
    else:
        continue
    break
assert depth == 6 and sequence == (0, 1, 0, 2, 1, 0)
print(f"raw sequence baseline: {tried} candidates to first solution")

with TemporaryDirectory() as path:
    tmp = Path(path)
    lib = tmp / "library"
    check(GEN, LIB / "Spec.yuta", lib)
    for file in ("Impl.yuta", "Proof.yuta"):
        assert (lib / file).read_bytes() == (LIB / file).read_bytes()
    check(GEN, "search", STRONG, LIB, tmp / "too-short", "5", error="depth 5 exhausted")
    assert not (tmp / "too-short").exists()
    for spec in (STRONG, WEAK):
        dst = tmp / spec.stem
        print(spec.stem, check(GEN, "search", spec, LIB, dst))
        impl, proof = dst / "Impl.yuta", dst / "Proof.yuta"
        for file in (impl, proof):
            assert file.read_bytes() == (EX / spec.stem / file.name).read_bytes()
        for row in inputs:
            value = check(VERIFY, "replay", spec, LIB, impl, proof, render(row))
            assert value == render(sorted(row) if spec == STRONG else (0,) * 4)
    # The weak proof cannot be relabelled to satisfy the strong contract.
    impl.write_text(impl.read_text().replace("Spec.Weak", "Spec.Order"))
    proof.write_text(proof.read_text().replace("Spec.Weak", "Spec.Order")
                     .replace("third);", "third, preserve);"))
    check(VERIFY, "replay", STRONG, LIB, impl, proof, error="local permutation")

    impl, proof = tmp / "Order/Impl.yuta", tmp / "Order/Proof.yuta"
    code, cert = impl.read_text(), proof.read_text()
    impl.write_text(code.replace("left(", "right(", 1))
    check(VERIFY, "replay", STRONG, LIB, impl, proof, error="disagree")
    impl.write_text(code)
    proof.write_text(cert.replace("left(12)", "left(13)"))
    check(VERIFY, "replay", STRONG, LIB, impl, proof, error="image size")
    # A consistent prefix of the trace still fails the requested goal.
    proof.write_text(cert.replace("    apply left(5);\n", ""))
    impl.write_text(code.replace("left(", "", 1).replace(") }", " }"))
    check(VERIFY, "replay", STRONG, LIB, impl, proof, error="ordering failed")
    impl.write_text(code)
    proof.write_text(cert)
    changed = tmp / "changed"
    copytree(LIB, changed)
    p = changed / "Impl.yuta"
    edited = p.read_text().replace("=> Quad(Low, High, c, d);",
                                   "=> Quad(High, Low, c, d);")
    assert edited != p.read_text()
    p.write_text(edited)
    check(VERIFY, "replay", STRONG, changed, impl, proof, error="violates law")

    partial = tmp / "Partial.yuta"
    partial.write_text(STRONG.read_text().replace("0, 1", "1, 0"))
    check(GEN, "search", partial, LIB, tmp / "none", error="local rule closure")
    partial.write_text(STRONG.read_text().replace("0, 1", "0, 4"))
    check(GEN, "search", partial, LIB, tmp / "none", error="position outside row")
    # Restrict the target, retaining the same proof-carrying rules.
    partial.write_text("\n".join(line for line in STRONG.read_text().splitlines()
                                 if "law second" not in line))
    dst = tmp / "pairs"
    assert "length=2 " in check(GEN, "search", partial, LIB, dst)
    assert check(VERIFY, "replay", partial, LIB, dst / "Impl.yuta", dst / "Proof.yuta",
                 render([1, 0, 1, 0])) == render([0, 1, 0, 1])
    print("B3.1: all 32 outputs, partial order and adversarial checks passed")
