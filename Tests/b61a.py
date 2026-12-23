"""B6.1 capability audit. Test the shipped CLI without patching the compiler."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import argparse

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin/yuta"


def audit(tmp, strict):
    counts = {"ok": 0, "rejected": 0, "gap": 0}

    def probe(label, cmd, *, want=None, reject=None, gap=None, exe=BIN):
        p = run([exe, *cmd], cwd=ROOT, capture_output=True, text=True, timeout=60)
        out = p.stdout.strip()
        err = p.stderr.strip().replace(str(tmp) + "/", "")
        if p.returncode == 0 and reject is None and out == want:
            status = "ok"
        elif p.returncode == 1 and reject and reject in err:
            status = "rejected"
        elif p.returncode == 1 and gap and gap in err:
            status = "gap"
        else:
            raise AssertionError((label, p.returncode, out, err, want, reject, gap))
        counts[status] += 1
        print(f"{status:8} {label}: {err or out}", flush=True)

    def file(name, src):
        path = tmp / (name + ".yuta")
        path.write_text(src)
        return path

    def verify(label, sources, *args, **checks):
        files = [file(name, text) for name, text in zip(("Spec","Impl","Proof"), sources)]
        probe(label, ["verify", *files, *args], **checks)

    def program(spec, impl):
        return spec.split("  law ")[0].rstrip() + "\n}\n" + impl

    def extend(spec, impl, sig, body):
        return (spec.replace("  law ", f"  {sig}\n  law ", 1),
                impl.rstrip()[:-1] + body + "\n}\n")

    s, i, h = [(ROOT / "Examples/B60" / (k+".yuta")).read_text()
               for k in ("Spec","Impl","Proof")]
    arg, result = "Pop(Full1(C, B))", "Taken(One0(C), B)"
    verify("ring.step", (s,i,h), "step", arg, want=result)
    names = (("RingTwo","TwoSeats"),("Ring","Seats"),("Page","Guest"),
             ("Full","Booked"),("Pop","Leave"),("Taken","Left"),("step","change"))
    def rename(text):
        for a,b in names:
            text = text.replace(a,b)
        return text
    verify("ring.renamed", list(map(rename,(s,i,h))), "change", rename(arg), want=rename(result))
    # Force the generator to operate on renamed declarations, then replay the
    # submission in a fresh CLI process against the unchanged renamed spec.
    path = file("Renamed", rename(s))
    generated = tmp / "generated"
    probe("ring.generate", [path, generated], exe=BIN.with_name("yuta-gen"),
          want=f"generated and rechecked {generated}")
    probe("ring.replay-generated", ["verify", path, generated/"Impl.yuta",
          generated/"Proof.yuta", "change", rename(arg)], want=rename(result))
    concrete = s.replace("Ring(Page)", "Ring").replace("Ring(T)", "Ring").replace(
        "(T, T)", "(Page, Page)").replace("(T)", "(Page)")
    verify("ring.closed", (concrete,i,h), "step", arg, want=result,
           gap="nested closed sums are not supported")
    sig = "fn reuse relay(linear req: Request): Result;"
    via = "fn relay(req) { step(req) }"
    rs, ri = extend(s,i,sig,via)
    probe("ring.chain", ["run",file("chain",program(rs,ri)),"relay",arg], want=result)
    branch = "fn relay(req) { case req { Push(q, x) => step(Push(q, x)); Pop(q) => step(Pop(q)); } }"
    probe("ring.branch", ["run",file("branch",program(rs,ri.replace(via,branch))),"relay",arg],
          want=result,gap="expected a RingTwo.Result constructor or bound field, found step")
    # No declaration means no type for the helper. Never silently make it public.
    verify("ring.undeclared", (s,ri,h), reject="undeclared function relay")
    verify("ring.public-no-law", (rs,ri,h), reject="unresolved operation relay")
    mutated = i.replace("Taken(One0(a), b)", "Taken(One0(b), a)")
    probe("ring.wrong-order-runs", ["run", file("wrong",program(s,mutated)), "step",arg],
          want="Taken(One0(B), C)")
    verify("ring.wrong-order", (s,mutated,h), reject="symbolic result violates law")
    verify("ring.missing-proof", (s,i,h.replace("fn take1 { fields Pop(Full1(a, b)); }","")),
           reject="proof must cover every law")
    for tag, body, error in [
        ("cycle", "relay(req)", "cyclic dependencies"),
        ("type", "step(step(req))", "incompatible handoff")]:
        probe("ring."+tag, ["check",file(tag,program(rs,ri.replace("step(req) }",body+" }")))],
              reject=error)

    # Same one-field result envelope, different elimination mode.
    ns = """Spec Test {
  inductive Key { K; }
  inductive Box { Wrap(Key); }
  inductive Count { Z; S(Count); }
  fn reuse wrap(linear n: Count): Box;
}
"""
    ni = """Impl Build : Spec.Test {
  fn wrap(n) { fold n { Z => Wrap(K); S(v) => v; } }
}
"""
    probe("fold.envelope", ["run",file("box",ns+ni),"S(Z)"],want="Wrap(K)",
          gap="use case for closed sums")
    probe("fold.plain", ["run",file("key",(ns+ni).replace(": Box;",": Key;").replace(
        "Wrap(K)", "K")),"S(Z)"], want="K")

    tree = (ROOT / "Examples/B50/Join.yuta").read_text().replace(
        "  fn reuse join", "  fn reuse turn(linear t: Tree(Bit)): Tree(Bit);\n  fn reuse join")
    for op in ("case","fold"):
        for use in (False,True):
            expr = "join(Give(l, x, r))" if use else "Node(r, x, l)"
            src = tree.rstrip()[:-1] + "fn turn(t) { " + op + " t { Empty => Empty; Node(l, x, r) => " + expr + "; } } }"
            label = "tree."+op+(".call" if use else ".inline")
            problem = "unknown constructor or field join" if op == "fold" else "constructor or bound field, found join"
            probe(label, ["run",file(label,src),"turn","Node(Node(Empty, On, Empty), Off, Empty)"],
                  want="Node(Empty, Off, Node(Empty, On, Empty))",gap=problem if use else None)

    # The callee works standalone and nested in an ordinary call chain.
    seq = (ROOT / "Examples/Data/List.yuta").read_text()
    value = "Cons(On, Cons(Off, Nil))"
    probe("list.chain", ["run",file("list",seq),"swapBack",value],want=value)
    called = seq.replace("Cons(y, Cons(x, rest))", "mark(Cons(x, Cons(y, rest)))")
    probe("list.branch", ["run",file("branchList",called),"swapFirst",value],
          want="Cons(On, Cons(On, Cons(On, Cons(Off, Nil))))",
          gap="constructor or bound field, found mark")
    # No recursive position here: isolate the proof route from induction.
    bs = """Spec Bits {
  inductive Bit { Off; On; }
  fn reuse keep(linear b: Bit): Bit;
  law off : keep(Off) = Off;
  law on : keep(On) = On;
}"""
    bi = "Impl Id : Spec.Bits { fn keep(b) { case b { Off => Off; On => On; } } }"
    bh = "Proof Refl : Spec.Bits for Impl.Id { fn off { fields Off; } fn on { fields On; } }"
    verify("bit.case", (bs,bi,bh), "keep","On",want="On")
    # No branches or recursive calls in the wrapper, all signatures have laws.
    ws, wi = extend(bs,bi,"fn reuse relay(linear v: Bit): Bit;","fn relay(v) { keep(v) }")
    ws = ws.rstrip()[:-1] + "law a : relay(Off) = Off; law b : relay(On) = On; }"
    wh = bh.rstrip()[:-1] + "fn a { fields Off; } fn b { fields On; } }"
    probe("bit.chain-run", ["run",file("relay",program(ws,wi)),"relay","On"],want="On")
    verify("bit.chain-proof", (ws,wi,wh), "relay","On",want="On",
           gap="equation proofs require case")
    fold = bi.replace("case b", "fold b")
    probe("bit.fold-run", ["run",file("bit",program(bs,fold)),"On"],want="On")
    verify("bit.fold-proof", (bs,fold,bh), "keep","On",want="On",gap="equation proofs require case")
    print(counts)
    if strict and counts["gap"]:
        raise SystemExit("remaining capability gaps")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--strict",action="store_true",help="fail on remaining capability gaps")
    with TemporaryDirectory() as root:
        audit(Path(root),parser.parse_args().strict)
