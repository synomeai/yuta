"""Local proof synthesis and replay. No generator invocation on the receiving side."""
import sys
from pathlib import Path
from itertools import product
from subprocess import run
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
from b28_cli import render, expected

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "Examples"
GEN = ROOT / ".lake/build/bin/yuta-gen"
VM = ROOT / ".lake/build/bin/yuta-old"
ORDER = EX / "B31/Order.yuta"
SUMMARY = EX / "B32/Summary.yuta"


def check(*cmd, error=None):
    p = run(cmd, cwd=tmp, capture_output=True, text=True, timeout=60)
    if error is None:
        assert p.returncode == 0, (cmd, p.stderr)
    else:
        assert p.returncode == 1 and error in p.stderr, (cmd, p.stderr, error)
    return p.stdout.strip()


def pair(path):
    return path / "Impl.yuta", path / "Proof.yuta"


def wide(n):
    def row(xs):
        return "Row(" + ", ".join(xs) + ")"

    target = ["Spec Order { use Spec.Cells; fn reuse arrange(linear x: Batch): Batch;"]
    spec = ["Spec Cells { inductive Bit { Low; High; }",
            "inductive Batch { " + row(["Bit"] * n) + "; }"]
    laws = []
    for i in range(n-1):
        target.append(f"law edge{i} : le(arrange, {i}, {i+1});")
        spec.append(f"fn reuse op{i}(linear x: Batch): Batch;")
        for a, b in product(("Low", "High"), repeat=2):
            xs = [f"v{j}" for j in range(n)]
            xs[i:i+2] = [a, b]
            ys = xs.copy()
            if a == "High" and b == "Low":
                ys[i:i+2] = [b, a]
            laws.append(f"law step{i}{a}{b} : op{i}({row(xs)}) = {row(ys)};")
    t, s, lib, out = tmp / "Wide.yuta", tmp / "Cells.yuta", tmp / f"lib{n}", tmp / f"wide{n}"
    t.write_text("\n".join(target + ["law preserve : permutation(arrange); }"]))
    s.write_text("\n".join(spec + laws + ["}"]))
    check(GEN, s, lib)
    fs = (t, s, *pair(lib))
    seq = [f"op{i}" for end in reversed(range(1, n)) for i in range(end)]
    check(GEN, "prove", *fs, out, *seq)
    check(VM, "local", *fs, out)
    xs = ["High", "Low"] * (n // 2)
    assert check(VM, "local", *fs, out, row(xs)) == row(sorted(xs, reverse=True))
    assert pair(out)[1].read_text().count("compare ") == len(seq)
    print(f"width={n}, domain={2**n}, local equations={len(laws)}, calls={len(seq)}")


with TemporaryDirectory() as folder:
    tmp = Path(folder)
    source = EX / "B30"
    cells = EX / "B31/Cells"
    a = (SUMMARY, source / "Format.yuta", *pair(source / "direct"))
    b = (ORDER, cells / "Spec.yuta", *pair(cells))
    recovery, ordered = tmp / "recovery", tmp / "ordered"
    for task, dst, sample in [(a, recovery, "Recovery"), (b, ordered, "Sorted")]:
        check(GEN, "prove", *task, dst)
        for f in pair(dst):
            assert f.read_bytes() == (EX / "B32" / sample / f.name).read_bytes()
        check(VM, "local", *task, dst)
    check(VM, "local", *a[:2], *pair(source / "rebuild"), recovery)
    for n in range(4):
        for xs in product(("V1", "V2", "Data"), repeat=n):
            assert check(VM, "local", *a, recovery, render(xs)) == expected(xs)[1]
    for row in product(("Low", "High"), repeat=4):
        raw = "Quad(" + ", ".join(row) + ")"
        want = "Quad(" + ", ".join(sorted(row, reverse=True)) + ")"
        assert check(VM, "local", *b, ordered, raw) == want

    # The target is supplied independently. Removing a clause cannot
    # turn proofs of a proper subset into a proof of total coverage.
    target = tmp / "Tampered.yuta"
    target.write_text("\n".join(x for x in SUMMARY.read_text().splitlines() if "path2" not in x))
    check(VM, "local", target, *a[1:], recovery, error="missing branch")
    target.write_text(SUMMARY.read_text().replace("= Cons(Data, v0)", "= Cons(V1, v0)"))
    check(VM, "local", target, *a[1:], recovery, error="wrong symbolic result")
    target.write_text(SUMMARY.read_text().replace("V1; V2;", "V2; V1;"))
    check(VM, "local", target, *a[1:], recovery, error="incompatible type")
    path = pair(recovery)[1]
    original = path.read_text()
    path.write_text(original.replace("rejected(2)", "rejected(1)"))
    check(VM, "local", *a, recovery, error="does not apply")
    path.write_text(original.replace("use success(4);", ""))
    check(VM, "local", *a, recovery, error="wrong path proof")
    path.write_text(original)
    code, proof = pair(ordered)
    cert = proof.read_text()
    proof.write_text(cert.replace("left(0, 1)", "left(1, 0)"))
    check(VM, "local", *b, ordered, error="unproved comparator")
    proof.write_text(cert)
    code.write_text(code.read_text().replace("left(", "middle(", 1))
    check(VM, "local", *b, ordered, error="wrong comparator")
    fail = tmp / "fail"
    check(GEN, "prove", *b, fail, "clear", error="not a local permutation")
    check(GEN, "prove", *b, fail, "left", "middle", "right", error="order unresolved")
    assert not fail.exists()
    # A true identity over an unconstrained field cannot be proved by
    # specializing that variable silently to one of the two constructors.
    small = tmp / "Flip.yuta"
    small.write_text("""Spec Flip {
      inductive Bit { A; B; }
      inductive Box { One(Bit); }
      fn reuse flip(linear r: Box): Box;
      law on : flip(One(A)) = One(B);
      law off : flip(One(B)) = One(A);
    }""")
    target.write_text("""Spec Identity {
      inductive Bit { A; B; }
      inductive Box { One(Bit); }
      fn reuse same(linear x: Box): Box;
      law identity : same(One(v)) = One(v);
    }""")
    check(GEN, small, tmp / "flip")
    args = (target, small, *pair(tmp / "flip"), tmp / "same")
    check(GEN, "prove", *args, "flip", "flip", error="refine input pattern")
    target.write_text(target.read_text().replace("law identity : same(One(v)) = One(v);",
        "law a : same(One(A)) = One(A); law b : same(One(B)) = One(B);"))
    check(GEN, "prove", *args)
    assert check(VM, "local", *args, "One(A)") == "One(A)"
    # A multiset proof can survive reordering arbitrary fields even without
    # a comparator summary. It cannot imply sortedness.
    small.write_text("""Spec Flip {
      inductive Bit { A; B; }
      inductive Row { Pair(Bit, Bit); }
      fn reuse swap(linear x: Row): Row;
      law flip : swap(Pair(x,y)) = Pair(y,x);
    }""")
    target.write_text("""Spec Preserve {
      use Spec.Flip;
      fn reuse move(linear x: Row): Row;
      law keep : permutation(move);
    }""")
    check(GEN, small, tmp / "swap")
    args = (target, small, *pair(tmp / "swap"), tmp / "move")
    check(GEN, "prove", *args, "swap")
    assert check(VM, "local", *args, "Pair(A,B)") == "Pair(B, A)"
    target.write_text(target.read_text().replace("law keep", "law order : le(move,0,1); law keep"))
    check(VM, "local", *args, error="order unresolved")
    # The chosen local proof rule is sufficient, not necessary.
    check(GEN, "prove", EX / "B31/Weak.yuta", *b[1:], fail, "clear", error="not a local permutation")
    wide(12)
    wide(20)
    print("B3.2b: auto composition, provider replacement, 56 cross-checks and rejection tests passed")
