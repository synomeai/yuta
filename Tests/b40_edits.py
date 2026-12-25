"""B4.0d–f reference model. Draft syntax below belongs only to this test."""
from dataclasses import dataclass, replace
from pathlib import Path
import re
from subprocess import run
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
from b32l_schedule import Store, Rule

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
EX = ROOT / "Examples/B32J"


def cycles():
    # Waiting on a type or on a value is different from a cyclic substitution.
    neq = frozenset([(0, 1), (1, 0)])
    rules = [Rule(("x", "y"), neq, wait_for=(v,)) for v in ("y", "x")]
    store = Store(dict(x=(0,1), y=(0,1)), rules, "fifo")
    assert store.settle() == "branch" and store.stats["suspended"] == 2
    branch = store.fork()
    branch.restrict("x", [0])
    branch.restrict("y", [0])
    assert branch.settle() == "conflict"
    assert store.solve() == ({(0,1),(1,0)}, set())
    # A later edit frees x. Restricting the old fixed point loses a solution.
    old = store.fork()
    old.restrict("x", [0])
    assert old.solve()[0] == {(0,1)}
    old.restrict("x", [0,1])
    assert old.solve()[0] != store.solve()[0]

    def assign(deps, key, refs):
        # Only direct finite term substitution, not structural recursion.
        todo, seen = list(refs), set()
        while todo:
            name = todo.pop()
            if name == key:
                return None
            if name not in seen:
                seen.add(name)
                todo.extend(deps.get(name, ()))
        return {**deps, key: refs}

    partial = assign({}, "x", ("y",))
    assert assign(partial, "y", ("x",)) is None
    assert assign(partial, "y", ("y",)) is None
    assert assign(partial, "y", ()) == {"x": ("y",), "y": ()}


@dataclass(frozen=True)
class Snapshot:
    target: str
    provider: tuple
    source: str
    proof: str


def invoke(*args):
    p = run(args, capture_output=True, text=True, timeout=30)
    if p.returncode not in (0,1):
        raise RuntimeError(p.stderr)
    return p.returncode, (p.stderr if p.returncode else p.stdout).strip()


class Editor:
    """Cache diagnostic content only. Rebind locations and always replay final files."""
    def __init__(self):
        self.cache = {}
        self.hits = 0

    def inspect(self, snap):
        with TemporaryDirectory() as tmp:
            d = Path(tmp)
            fs = [d / f"{name}.yuta" for name in ("Target","Spec","Impl","Proof")]
            for f, src in zip(fs, (snap.target, *snap.provider), strict=True):
                f.write_text(src)
            # Only the generated unary-call template is supported here.
            match = re.fullmatch(r"Impl Linked : Spec.Receipt \{\s*fn composed\(input0\)"
                                 r"\s*\{\s*(\?next|_|\w+)\((\w+)\(input0\)\)\s*\}\s*\}\s*",
                                 snap.source)
            if not match:
                return ("unsupported",)
            name, first = match.groups()
            loc = (snap.source.count("\n", 0, match.start(1))+1,
                   match.start(1)-snap.source.rfind("\n", 0, match.start(1)))
            key = (snap.target, snap.provider, first)
            if key not in self.cache:
                self.cache[key] = invoke(BIN/"yuta-gen", "refine", *fs, first)
            else:
                self.hits += 1
            err, goal = self.cache[key]
            if err:
                return ("prefix rejected", loc, goal)
            if name == "?next":
                return ("explicit", loc, goal, "proof blocked")
            out = d / "out"
            if name == "_":
                err, _ = invoke(BIN/"yuta-gen", "prove", *fs, out, "--after", first)
                if err:
                    return ("unresolved", loc, goal)
                # --after is permitted to synthesize more than one call.
                # Accept only an actual solution for this single slot.
                code = (out / "Impl.yuta").read_text()
                chosen = re.search(r"\{ (\w+)\(" + re.escape(first) + r"\(input0\)\) \}", code)
                if not chosen:
                    return ("unresolved", loc, goal)
                name = chosen[1]
            else:
                out.mkdir()
            code = snap.source[:match.start(1)] + name + snap.source[match.end(1):]
            if snap.proof == "?proof":
                return ("obligation", loc, goal, code, snap.target, snap.provider)
            (out / "Impl.yuta").write_text(code)
            (out / "Proof.yuta").write_text(snap.proof)
            err, msg = invoke(BIN/"yuta-old", "local", *fs, out, "Cons(B, Nil)")
            return ("rejected" if err else "checked", loc, goal, msg)


def edits():
    provider = tuple((EX/f"{s}.yuta").read_text() for s in ("Spec","Impl","Proof"))
    source = "Impl Linked : Spec.Receipt {\n  fn composed(input0) { ?next(seal(input0)) }\n}\n"
    start = Snapshot((EX/"Goal.yuta").read_text(), provider, source, "?proof")
    with TemporaryDirectory() as tmp:
        out = Path(tmp)/"solution"
        p = invoke(BIN/"yuta-gen", "prove", EX/"Goal.yuta",
                   *(EX/f"{s}.yuta" for s in ("Spec","Impl","Proof")), out)
        assert p[0] == 0
        proof = (out/"Proof.yuta").read_text()
    implicit = replace(start, source=source.replace("?next", "_"))
    done = replace(implicit, proof=proof)
    explicit_done = replace(done, source=source.replace("?next", "deliver"))
    bad_provider = (provider[0],provider[1].replace("Cons(B, xs)", "Cons(B, Nil)"),provider[2])
    session = Editor()

    def compare(snap, state):
        result = session.inspect(snap)
        assert result == Editor().inspect(snap), result
        assert result[0] == state, result
        return result

    a = compare(start, "explicit")
    moved = compare(replace(start, source=source.replace("  fn", "\n     fn")), "explicit")
    assert a[1] != moved[1] and a[2] == moved[2]
    b = compare(implicit, "obligation")
    assert b[2] == a[2] and "deliver(seal(input0))" in b[3]
    assert compare(done, "checked")[-1] == "Cons(B, Cons(A, Cons(B, Nil)))"
    compare(explicit_done, "checked")
    compare(replace(start, source=source.replace("seal(", "deliver(")), "prefix rejected")
    compare(replace(done, provider=bad_provider), "prefix rejected")
    compare(replace(done, proof=proof.replace("receive(0)", "empty(0)")), "rejected")
    compare(replace(explicit_done, source=explicit_done.source.replace("deliver(", "seal(")), "rejected")
    changed = start.target.replace("Cons(B,", "Cons(A,")
    assert compare(replace(start, target=changed), "explicit")[2] != a[2]
    compare(replace(explicit_done, target=changed), "rejected")
    compare(replace(start, source=source.replace("seal(input0)", "seal(stale)")), "unsupported")
    assert compare(start, "explicit") == a
    compare(done, "checked")
    print("14 revisions matched fresh runs; diagnostic cache hits", session.hits)


if __name__ == "__main__":
    cycles()
    edits()
