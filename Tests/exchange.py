"""Receiver-fixed exchange. Check process status and absence of fallback output."""
from dataclasses import replace
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from b45_compare import OLD, REV, WEAK, YUTA, mirror, names, put

EX = Path(__file__).resolve().parents[1] / "Examples"


def check(*args, code=0, contains=""):
    p = run([YUTA, "exchange", *args], capture_output=True, text=True, timeout=30)
    assert p.returncode == code, p
    if code:
        assert not p.stdout and contains in p.stderr, p
    else:
        assert not p.stderr and contains in p.stdout, p
    return p.stdout.strip()


def direct(tmp):
    spec, a, proof = [EX / "B60" / (n + ".yuta") for n in ("Spec", "Impl", "Proof")]
    b = EX / "B61/Impl.yuta"
    use = ["--run", "step", "Pop(Full1(C,B))"]
    explicit = ["--proofs", proof, proof]
    for current, new in ((a, b), (b, a)):
        check(spec, current, new, contains=str(new))
        for opts in ([], explicit):
            assert check(spec, current, new, *opts, *use) == "Taken(One0(C), B)"
    check(spec, a, b, "--run", "take", "Empty0", code=1, contains="unknown function")
    check(spec, a, b, "--run", "step", "Pop(A)", code=1)
    check(spec, a, b, "--run", "step", code=2)
    check(spec, a, b, "--proofs", proof, code=2)
    check(spec, a, b, "--proofs", proof, tmp / "missing", code=1)
    bad = tmp / "candidate.yuta"
    bad.write_text(b.read_text().replace("Taken(One0(a), b)", "Taken(One0(b), a)"))
    # The particular requested input is fine. A different branch is wrong.
    good = ["--run", "step", "Pop(Empty0)"]
    check(spec, a, bad, *explicit, *good, code=1, contains="candidate: take1")
    check(spec, bad, b, *explicit, *good, code=1, contains="current: take1")
    check(spec, a, bad, *good, code=1, contains="counterexample")
    bad.write_text(b.read_text().replace("Busy(Full0(a, b), x)", "Busy(Full0(a, b), b)"))
    check(spec, a, bad, *good, code=1, contains="must be used once")
    bad.write_text(b.read_text().replace("Impl Slots", "Impl Other"))
    check(spec, a, bad, *explicit, *good, code=1, contains="wrong proof provider")
    check(spec, a, bad, *good, contains="Vacant(Empty0)")
    for kind, op, x, y in [("Tree", "rotateRight", "Node(Node(Empty,Off,Empty),On,Empty)",
                            "Node(Empty, Off, Node(Empty, On, Empty))"),
                           ("List", "swapFirst", "Cons(Off,Cons(On,Nil))", "Cons(On, Cons(Off, Nil))")]:
        d = EX / "Data" / kind
        assert check(d / "Spec.yuta", d / "Impl.yuta", EX / f"B61/{kind}.yuta",
                     "--run", op, x) == y
    bad.write_text("Impl Id : Spec.Natural { fn same(x) { x } }")
    check(EX / "B61/NatSpec.yuta", bad, EX / "B61/NatFold.yuta", "--run",
          "same", "Zero", code=3, contains="candidate: ")


def linked(tmp):
    old, new = tmp / "old", tmp / "new"
    put(old, OLD)
    args = ["--linked", old, new]
    use = ["--run", "arrange", names[8]]
    other = replace(OLD, code=mirror(OLD.code), proof=mirror(OLD.proof))
    for offer in (OLD, other):
        put(new, offer)
        check(*args, contains="verified linked replacement")
        assert check(*args, *use) == names[1]
    check(*args, "--run", "clear", names[0], code=1)
    check(*args, "--run", "arrange", "bad", code=1)
    check(*args, "--old-inputs", "[]", code=2)
    for offer, count in ((WEAK, 15), (REV, 14)):
        put(new, offer)
        # Even a named input satisfying both contracts cannot bypass the audit.
        check(*args, "--run", "arrange", names[0], code=1,
              contains=f"receiver violations: {count}, first:")
    # Distinguish the candidate from a silent fallback to the old constant output.
    put(old, WEAK)
    put(new, OLD)
    assert check(*args, *use) == names[1]
    put(old, OLD)
    put(new, replace(other, proof=OLD.proof))
    check(*args, *use, code=1, contains="candidate:")
    put(new, OLD)
    put(old, replace(other, proof=OLD.proof))
    check(*args, *use, code=1, contains="current:")


with TemporaryDirectory() as tmp:
    direct(Path(tmp))
    linked(Path(tmp))
print("exchange: ring both ways, tree, list, pending, receiver laws, linked dependencies and stale proofs passed")
