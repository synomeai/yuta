"""Full constructor equality through the production CLI. No Lean export."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
cli = root / ".lake/build/bin/yuta-old"
ex = root / "Examples/B64"
files = (ex / "Initial.yuta", root / "Examples/B63/Ring.yuta", ex / "InitProof.yuta")


def invoke(*args, reject=None):
    p = run([cli, *args], cwd=root, capture_output=True, text=True, timeout=30)
    if reject:
        assert p.returncode == 1 and reject in p.stderr, (args, reject, p)
    else:
        assert p.returncode == 0, p
    return p


ok = invoke("induct", *files)
assert "Circular.init: recursive fields = 1, symbolic cases = 2" in ok.stdout
step = "Ring(i,S(j),b,S(e),q,w,h)"
base = "Ring(Z,Z,Z,S(Z),Empty,Empty,Nil)"
wrong = "init/More: equality mismatch"
cases = [
    (1, step, "Ring(b,S(j),i,S(e),q,w,h)", None),
    (1, step, "Ring(i,j,b,S(e),q,w,h)", wrong),
    (1, step, "Ring(i,S(j),b,e,q,w,h)", wrong),
    (1, step, "Ring(j,S(i),b,S(e),q,w,h)", wrong),
    (1, step, "Ring(i,S(j),b,S(e),q,w,Miss(h))", wrong),
    (1, base, base.replace("Nil", "Saved(Nil)"), "init/One: equality mismatch"),
    (1, base, base.replace("Empty", "Snoc(Empty,A)", 1), "init/One: equality mismatch"),
    (1, base, base.replace("Empty,Nil", "Snoc(Empty,B),Nil"), "init/One: equality mismatch"),
    (0, "More(x) => S(x)", "More(x) => x", wrong),
    (0, "One => Z", "One => S(Z)", "init/One: equality mismatch"),
    (0, "One => Z;", "", "observer case count"),
    (0, "One => Z;", "More(y) => S(y);", "missing observer case"),
    (0, "More(x)", "More", "observer arity"),
    (0, "S(x)", "S(y)", "unknown constructor or field"),
    (0, "S(x)", "S(Empty)", "unknown constructor or field"),
    (0, "S(k)", "S(k,k)", "wrong arity"),
    (0, "Empty,Nil", "k,Nil", "incompatible handoff"),
    (0, "More(x)", "More(Z)", "shadows constructor"),
    (0, "k : Count", "Z : Count", "shadows constructor"),
    (2, "More(ih)", "More(field)", "ih required"),
    (2, "induct One;", "induct One(ih);", "ih required"),
    (2, "induct One;", "", "induction case count"),
    (2, "induct One;", "induct More(ih);", "missing induction case"),
]
with TemporaryDirectory() as tmp:
    changed = Path(tmp) / "Changed.yuta"
    for index, old, new, reason in cases:
        paths = list(files)
        text = paths[index].read_text()
        assert text.count(old) == 1, old
        changed.write_text(text.replace(old, new))
        paths[index] = changed
        if index == 1:
            invoke("check", changed)
        result = invoke("induct", *paths, reject=reason)
        if reason and "mismatch" in reason:
            assert "expected Ring(" in result.stderr and "got Ring(" in result.stderr

    # Distinct symbols for siblings. Equating them would hide the swap.
    spec, src, proof = [Path(tmp) / f"{name}.yuta" for name in ("Spec", "Impl", "Proof")]
    spec.write_text("""Spec Shapes {
      law copy : Tree => Tree equals k where k : Tree {
        Tip => Tip;
        Fork(l,r) => Fork(l,r);
      }
    }""")
    src.write_text("""Spec Shapes {
      inductive Tree { Tip; Fork(Tree,Tree); }
      fn reuse copy(linear t: Tree): Tree;
    }
    Impl Same : Spec.Shapes {
      fn copy(t) { fold t { Tip => Tip; Fork(a,b) => Fork(a,b); } }
    }""")
    proof.write_text("""Proof Shape : Spec.Shapes for Impl.Same {
      fn copy { induct Tip; induct Fork(ih,ih); }
    }""")
    invoke("induct", spec, src, proof)
    original = src.read_text()
    src.write_text(original.replace("fold t", "case t"))
    invoke("check", src)
    invoke("induct", spec, src, proof, reject="expected recursive fold routes")
    src.write_text(original.replace("fn copy(t)", """
      fn reuse inspect(linear a: Tree): Tree {
        case a { Tip => Tip; Fork(l,r) => Fork(l,r); }
      }
      fn copy(t)""").replace("=> Fork(a,b)", "=> Fork(inspect(a),b)"))
    invoke("check", src)
    invoke("induct", spec, src, proof, reject="unresolved inspection of #child0")
    src.write_text(original.replace("=> Fork(a,b)", "=> Fork(b,a)"))
    invoke("check", src)
    invoke("induct", spec, src, proof, reject="copy/Fork: equality mismatch")
print(f"B6.4c1: init, {len(cases)} variants, 4 binary tree cases checked")
