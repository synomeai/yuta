"""Replay public laws before executing. Mutated candidates must not emit a result."""
from pathlib import Path
import re
from subprocess import run
from tempfile import TemporaryDirectory

from b63 import cases, cli, ring, root

ex = root / "Examples/P1"
spec, proof = ex / "FIFO.yuta", ex / "Proof.yuta"
tree = root / "Examples/B64/Tree.yuta"
tree_args = (ex / "Tree.yuta", tree, ex / "TreeProof.yuta")


def verify(*args, stdin=None, error=None, status=1):
    p = run([cli, "verify", *args], cwd=root, input=stdin, text=True,
            capture_output=True, timeout=300)
    if error is not None:
        assert p.returncode == status and error in p.stderr and not p.stdout, p
    else:
        assert p.returncode == 0 and not p.stderr, p
    return p.stdout.strip()


def exercise():
    assert "initial, history, resources, latePut, lateGet" in verify(spec, ring, proof)
    verify(spec, ring, error="model proof required", status=3)
    assert verify(spec, ring, proof, "init", "One") == "Ring(Z, Z, Z, S(Z), Empty, Empty, Nil)"
    verify(spec, ring, proof, "run", "Zero", error="unknown constructor")
    verify(spec, ring, proof, "push", "Begin", error="unknown function")
    assert verify(spec, ring, proof, "run", "Grow(Get(Begin))").startswith("Invalid(")
    rows = list(cases())
    actual = verify(spec, ring, proof, "--batch", "run",
                    stdin="".join(x+"\n" for _, _, x, _ in rows)).splitlines()
    assert len(actual) == len(rows) == 278
    for (n, k, x, state), got in zip(rows, actual):
        assert got == f"Live({state})", (n, k, x, got, state)
    print("P1: 278 verified prefixes, physical slots / VM / UK observation after UK2 replay", flush=True)
    assert verify(*tree_args, "copy", "Fork(Leaf(Red),Leaf(Blue))") == "Done(Fork(Leaf(Red), Leaf(Blue)))"


def exchange():
    direct = ex / "Direct.yuta", ex / "DirectProof.yuta"
    fold = tree_args[1:]
    for a,b in [(fold,direct),(direct,fold)]:
        for previous,selected in [(a[1],b[1]), (a[1],a[1]), (b[1],b[1])]:
            p = run([cli, "exchange", tree_args[0], a[0], b[0], "--proofs",
                     previous, selected, "--run", "copy", "Fork(Leaf(Blue),Leaf(Red))"],
                    text=True, capture_output=True, timeout=30)
            if previous == a[1] and selected == b[1]:
                assert p.returncode == 0 and p.stdout.strip() == "Done(Fork(Leaf(Blue), Leaf(Red)))", p
            else:
                assert p.returncode == 1 and not p.stdout, p
    print("P1: tree direct / fold exchange and stale proofs passed")


def renamed(tmp):
    # Keep the mathematical primitives and proof instructions intact.
    names = """
        Circular Rotation Ring State Queue Page A B C Snoc Empty Count Z S
        Capacity One More Log View Offer Invalid Seed Live Grow Begin Put Get
        Ops start enqueue dequeue init run push pop front advance eval seed cap
        pred script first put get total returned issued fifo observe Rel correct
        items events initForm pushOK popOK readOK eventsOK putTotal getTotal
        seedOK simulation track ledger recordPair balance initial history resources latePut lateGet
        Saved Read Nil Refused Miss First None Wait Pending Write Scan Visit
        Add Input take grow offer finish
    """.split()
    tokens = re.compile(r"\b(" + "|".join(names) + r")\b")
    paths = []
    for path in (spec, ring, proof):
        dest = tmp / ("alt" + path.name)
        dest.write_text(tokens.sub(lambda m: "alt" + m.group(), path.read_text()))
        paths.append(dest)
    assert verify(*paths, "altrun", "altPut(altBegin,altB)") == (
        "altLive(altRing(altZ, altZ, altZ, altZ, "
        "altSnoc(altEmpty, altB), altEmpty, altSaved(altNil)))")
    print("P1: renamed declarations, methods and laws passed", flush=True)


def mutations(tmp):
    edits = [
        (ring, "i,S(j),b,S(e),q,w,h", "i,j,b,S(e),q,w,h"),
        (ring, "First(Snoc(t,x),y)", "First(Snoc(t,y),x)"),
        (ring, "Refused(h,x)", "Read(h,x)"),
        (ring, "Empty,w,Miss(h)", "Empty,w,Saved(h)"),
        (ring, "w,t,Read(h,x)", "t,w,Read(h,x)"),
        (ring, "Live(s) => Live(s);", "Live(s) => Invalid(s);"),
        (ring, "Seed(n) => Seed(More(n));", "Seed(n) => Seed(n);"),
        (ring, "Live(s) => Invalid(s);", "Live(s) => Live(s);"),
        (ring, "Saved(h)", "h"),
        (spec, "cat(leftOf(m),singleton(x))", "cat(singleton(x),leftOf(m))"),
        (spec, "pair(nilList,Nil)", "pair(nilList,Miss(Nil))"),
        (spec, "arm(Read(t,x),plus(returned(t),oneN))", "arm(Read(t,x),returned(t))"),
        (proof, "cat(items(q),items(w))", "cat(items(w),items(q))"),
        (spec, "cat(items(q),items(w))", "cat(items(w),items(q))"),
        (tree, "Done(Fork(l,r))", "Done(Fork(r,l))"),
    ]
    for path, before, after in edits:
        changed = tmp / path.name
        assert before in path.read_text()
        changed.write_text(path.read_text().replace(before, after))
        if path in (ring, tree):
            run([cli, "check", changed], capture_output=True, check=True, timeout=30)
        args = (*tree_args, "copy", "Leaf(Red)") if path == tree else (spec, ring, proof, "run", "Begin")
        verify(*(changed if a == path else a for a in args), error="error:")
    print(f"P1: {len(edits)} well-formed changes rejected", flush=True)
    for path, old, new, why in [
        (ring, "Snoc(q,x)", "Snoc(Snoc(q,x),x)", "must be used once"),
        (ring, "Refused(h,x)", "Miss(h)", "must be used once"),
        (spec, "operation(init,Capacity,State)", "operation(init,Count,State)", "changed signature"),
        (spec, "shape(Page,A,B,C)", "shape(Page,B,A,C)", "changed interface"),
        (proof, "Impl.Rotation", "Impl.Other", ""),
        (proof, "prove(initial,simplify(initForm,observe,items,events));", "", "missing proof"),
        (proof, "prove(history,", "prove(other,", "unknown law"),
        (spec, "shape(Queue,Empty,Snoc(Queue(T),T))", "shape(Queue,Empty)", "changed interface"),
        (proof, "facts(a,l,u,v,byEq)", "facts(a,u,l,v,byEq)", "error:"),
        (proof, "pushOK,popOK", "pushOK,pushOK", "error:"),
        (proof, "balance(cap(k),h)", "balance(pred(k),h)", "error:"),
        (proof, "inductionOn(p,", "assume(p,", "error:"),
    ]:
        bad = tmp / path.name
        assert old in path.read_text()
        bad.write_text(path.read_text().replace(old, new))
        verify(*(bad if a == path else a for a in (spec, ring, proof)), "run", "Begin", error=why)
    print("P1: linearity, receiver interface and proof boundary passed")


if __name__ == "__main__":
    exercise()
    exchange()
    with TemporaryDirectory() as tmp:
        mutations(Path(tmp))
        renamed(Path(tmp))
