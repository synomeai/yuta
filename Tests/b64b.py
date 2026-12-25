"""Structural induction on checked folds, using the production CLI alone."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
cli = root / ".lake/build/bin/yuta-old"
ex = root / "Examples/B64"
front = (ex / "Order.yuta", root / "Examples/B63/Ring.yuta", ex / "Front.yuta")
tree = tuple(ex / f"{name}.yuta" for name in ("TreeOrder", "Tree", "TreeProof"))


def verify(paths, expected, reject=False):
    p = run([cli, "induct", *paths], capture_output=True, text=True, timeout=30)
    assert p.returncode == int(reject), p
    assert expected in (p.stderr if reject else p.stdout), p


verify(front, "Circular.front: recursive fields = 1, symbolic cases = 3")
verify(tree, "Traversal.copy: recursive fields = 2, symbolic cases = 2")
with TemporaryDirectory() as tmp:
    changed = Path(tmp) / "Changed.yuta"
    for fixture, index, old, new, reason in [
        (front, 1, "First(Snoc(t,x),y)", "First(Snoc(t,y),x)", "front/Snoc: order mismatch"),
        (front, 1, "First(Snoc(t,x),y)", "First(Snoc(t,x),x)", "must be used once"),
        (front, 0, "word(y,t)", "word(t,y)", "order mismatch"),
        (front, 0, "word(y,t)", "word(y,y)", "use each field exactly once"),
        (front, 0, "word(y,t)", "word(y)", "use each field exactly once"),
        (front, 0, "preserves Page", "preserves Count", "wrong payload"),
        (front, 0, "None => word;", "", "incomplete observer"),
        (front, 2, "ih,field", "ih,ih", "ih required"),
        (front, 2, "ih,field", "field,field", "ih required"),
        (front, 2, "induct Empty;", "", "case count"),
        (front, 2, "induct Empty;", "induct Snoc(ih,field);", "missing induction case"),
        (front, 2, "Impl.Rotation", "Impl.Other", "Rotation"),
        (tree, 1, "Done(Fork(l,r))", "Done(Fork(r,l))", "copy/Fork: order mismatch"),
        (tree, 2, "ih,ih", "ih,field", "ih required"),
    ]:
        paths = list(fixture)
        src = paths[index].read_text()
        assert old in src
        changed.write_text(src.replace(old, new, 1))
        paths[index] = changed
        if "order mismatch" in reason and index == 1:
            run([cli, "check", changed], check=True, capture_output=True, timeout=30)
        verify(paths, reason, reject=True)
    # A well-typed case over the same constructors has no induction rule.
    changed.write_text(front[1].read_text().replace("fold q", "case q").replace(
        "visit(Visit(v,x))", "First(v,x)"))
    run([cli, "check", changed], check=True, capture_output=True, timeout=30)
    verify((front[0], changed, front[2]), "expected recursive fold routes", True)
    # Rebinding names is harmless. Rejecting a mutation must not depend on text identity.
    changed.write_text(front[1].read_text().replace("visit(", "route("))
    verify((front[0], changed, front[2]), "symbolic cases = 3")
print("B6.4b: front, binary tree, renamed helper and 15 counterexamples checked")
