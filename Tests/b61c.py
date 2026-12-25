"""Black-box tests of the public signature, local scope, and receiver."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin/yuta-old"
SPEC, BASE, PROOF = [ROOT / f"Examples/B60/{s}.yuta" for s in ("Spec", "Impl", "Proof")]
SPLIT = ROOT / "Examples/B61/Impl.yuta"
SRC = """Spec S {
  inductive Bit { O; I; }
  inductive Flag { No; Yes; }
  inductive Box(T) { Put(T); }
  inductive Two { Both(Bit, Bit); }
  fn reuse go(linear x: Bit): Bit;
}
Impl Lib : Spec.S {
  fn go(x) { a(x) }
  fn reuse a(linear y: Bit): Bit { case y { O => b(O); I => I; } }
  fn reuse b(linear z: Bit): Bit { Iden(z) }
  fn reuse Iden(linear z: Bit): Bit { z }
  fn reuse spare(linear t: Box(Flag)): Box(Flag) { t }
}
"""


def main(tmp):
    counts = [0, 0]

    def probe(*args, want=None, reject=None):
        r = run([BIN, *args], capture_output=True, text=True, timeout=60, cwd=ROOT)
        ok = (r.returncode == 1 and reject in r.stderr if reject is not None
              else r.returncode == 0 and want == r.stdout.strip())
        assert ok, (args, r.returncode, r.stdout, r.stderr, want, reject)
        counts[r.returncode] += 1

    src = tmp / "Lib.yuta"
    src.write_text(SRC)
    probe("run", src, "O", want="O")
    probe("run", src, "a", "O", reject="unknown function a")
    p = tmp / "Hidden.yutap"
    p.write_text("source Lib.yuta\ntarget S Impl.Lib\nentry b input\n")
    probe("check", p, reject="unknown function b")
    for old, new, err in [
        ("Iden(z)", "go(z)", "cyclic dependencies"),
        ("{ t }", "{ spare(t) }", "cyclic dependencies"),
        ("Box(Flag)", "Box(Missing)", "unknown type Missing"),
        (": Box(Flag) { t", ": Box(Bit) { t", "incompatible handoff"),
        ("fn reuse spare", "fn reuse go", "duplicate declaration"),
        ("fn reuse spare", "fn reuse Put", "duplicate declaration"),
        ("fn go(x)", "fn go(b)", "shadows"),
        ("fn go(x)", "fn missing(x)", "undeclared function"),
        ("Iden(z)", "missing(z)", "unknown constructor"),
        ("{ t }", "{ Put(No) }", "spare:"),
        ("Box(Flag)): Box(Flag) { t }", "Bit): Two { Both(t,t) }", "spare:"),
        ("fn reuse go(linear x: Bit): Bit;", "", "missing function signature"),
    ]:
        assert old in SRC
        src.write_text(SRC.replace(old, new))
        probe("check", src, reject=err)

    for file, fn, a, b, value, expected in [
        ("Double", "double", "Nat","Nat","Succ(Zero)", "Succ(Succ(Zero))"),
        ("Mirror", "mirror","Doc(Mark)","Doc(Mark)","Join(Blank,A,Text(B))","Join(Text(B), A, Blank)"),
        ("Convert", "convert","List(Bit)","Stack(Bit)","Cons(On,Nil)","Push(Empty, On)"),
    ]:
        text = (ROOT / f"Examples/B26/{file}.yuta").read_text()
        start = text.index(f"fn {fn}(")
        end = text.index(")", start)
        arg = text[start:end].split("(")[1]
        src.write_text(text[:start] + f"fn {fn}(x) {{ helper(x) }}\n"
                       + f"fn reuse helper(linear {arg}: {a}): {b}" + text[end+1:])
        probe("run", src, value, want=expected)
    probe("check", SPEC, "--impl", SPLIT, want="checked Spec.RingTwo Impl.Slots entry step (laws unverified)")
    probe("run", SPEC, "--impl", SPLIT, "Pop(Full1(C,B))", want="Taken(One0(C), B)")
    probe("run", SPEC, "--impl", SPLIT, "take", "Empty0", reject="unknown function take")
    # Six laws flow through the same private take(q).
    probe("verify", SPEC, SPLIT, PROOF, want="verified Spec.RingTwo Impl.Slots")
    src.write_text(BASE.read_text().rstrip()[:-1] + "fn reuse h(linear x: Page): Page { x } }")
    probe("verify", SPEC, src, PROOF, "h", "A", reject="unknown function h")
    src.write_text(src.read_text().replace("Page { x }", "Page { A }"))
    probe("verify", SPEC, src, PROOF, reject="h:")
    print(f"UK1.1 / B6.1c: {counts[0]} accepted, {counts[1]} rejected")


if __name__ == "__main__":
    with TemporaryDirectory() as d:
        main(Path(d))
