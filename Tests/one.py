"""The single language for Spec, Impl and Proof: what it accepts, runs and rejects."""
import pathlib
import subprocess
import tempfile

from b63 import cases

ROOT = pathlib.Path(__file__).resolve().parent.parent
HERE = ROOT / "Examples/One"
BIN = ROOT / ".lake/build/bin/yuta1"


def call(files, *run):
    tail = ["--run", *run] if run else []
    p = subprocess.run([BIN, *map(str, files), *tail], capture_output=True, text=True, timeout=120)
    return p.returncode, (p.stdout + p.stderr).strip()


def accepts(files, *run, says=None):
    code, out = call(files, *run)
    assert code == 0, (files, run, out)
    if says is not None:
        assert out == says, (files, run, out, says)


def rejects(files, reason, *run):
    code, out = call(files, *run)
    assert code == 1 and reason in out, (files, run, out, reason)


def mutant(path, old, new, reason, before=(), after=()):
    source = path.read_text()
    assert source.count(old) >= 1, (path, old)
    with tempfile.TemporaryDirectory() as d:
        bad = pathlib.Path(d) / path.name
        bad.write_text(source.replace(old, new, 1))
        rejects([*before, bad, *after], reason)


WORDS, LAWS, DESK, COMPILER = (HERE / f"{n}.yuta" for n in ("Words", "Laws", "Desk", "Compiler"))
FRAME, QUEUE = HERE / "Frame", HERE / "Queue"

# One module at a time.
for f in (WORDS, LAWS, DESK, COMPILER):
    accepts([f], says="checked")

for name, inputs, out in [
    ("join", ["Cons(Open, Nil)", "Cons(Close, Nil)"], "Cons(Open, Cons(Close, Nil))"),
    ("skip", ["Next(End, A)", "End"], "End"),
    ("twice", ["Next(End, B)"], "(Next(End, B), Next(End, B))"),
    ("name", ["Name(Next(End, B))"], "Ok(Next(End, B))"),
    ("name", ["Open"], "Bad"),
    ("rev", ["Cons(Open, Cons(Close, Nil))", "Nil"], "Cons(Close, Cons(Open, Nil))"),
    ("swap", ["Call(A, More(Call(B, None), None))"], "Call(B, More(Call(A, None), None))"),
    ("tails", ["Cons(Open, Cons(Close, Nil))"], "Cons(Cons(Close, Nil), Cons(Nil, Cons(Nil, Nil)))"),
]:
    accepts([WORDS], name, *inputs, says=out)
accepts([COMPILER], "exec", "Push(Suc(Zed), Push(Suc(Suc(Zed)), Sum(Halt)))", "Bottom",
        says="Top(Suc(Suc(Suc(Zed))), Bottom)")
accepts([DESK], "clear", "Full(Cell(Ink), Full(Cell(Blank), Empty))",
        says="Full(Cell(Blank), Full(Cell(Blank), Empty))")

# Wrong programs and wrong proofs.
for path, old, new, reason in [
    (WORDS, "_ => Bad;", "", "no case for Open"),
    (WORDS, "Ok(w)", "w", "type mismatch"),
    (WORDS, "rev(r, Cons(t, done))", "rev(a, Cons(t, done))", "direct part"),
    (WORDS, "x: Word, y: Word): Word { y }", "once x: Word, y: Word): Word { y }", "exactly once"),
    (WORDS, "rewrite join_nil(r); ", "", "the two sides differ"),
    (WORDS, "data Token {", "data Token { Open;", "repeats a constructor"),
    (COMPILER, "Top(add(a, b), r)", "Top(add(b, a), r)", "the two sides differ"),
    (COMPILER, "exec(k, Top(n, s))", "exec(k, s)", "the two sides differ"),
    (COMPILER, "rewrite correct(b, Sum(k), Top(value(a), s));", "", "the two sides differ"),
    (LAWS, "Suc(m) => not_odd(m); }", "Suc(m) => not_even(m); }", "type mismatch"),
    (LAWS, "Fork(ts) => flips_count(ts)", "Fork(ts) => refl", "the two sides differ"),
    (LAWS, "Suc(m) => odd(m); }", "Suc(m) => No; }", "type mismatch"),
    (LAWS, "Sucs(m, m, le_refl(m))", "Zeros(Suc(m))", "expected"),
    (LAWS, "Fork(Trees); }", "Fork(Trees); Twig(Trees -> Nat); }", "may hold Tree itself"),
    (DESK, "Full(write(c, Blank), clear(r))", "clear(r)", "exactly once"),
    (DESK, "write(d, p)", "write(c, p)", "exactly once"),
    (DESK, "type Slots {", "data Box { Box(Cell); } type Slots {", "holds a resource"),
    (DESK, "law copied(once c: Cell)", "law copied(c: Cell)", "exactly once"),
]:
    mutant(path, old, new, reason)

# Two fillers of one Spec, in either position.
spec = FRAME / "Spec.yuta"
accepts([spec], says="checked, open: Frame.frame, Frame.layout")
for part in ("Direct", "Routed"):
    accepts([spec, FRAME / f"{part}.yuta"], says="checked")
    accepts([spec, FRAME / f"{part}.yuta"], "frame", "Then(Then(None, Child), Erased)", says="Dead(Live(Dead(Outer)))")
rejects([spec, FRAME / "Direct.yuta", FRAME / "Routed.yuta"], "filled twice")
mutant(FRAME / "Direct.yuta", "Child => Live(Dead(g))", "Child => Dead(Live(g))", "the two sides differ", [spec])
mutant(FRAME / "Direct.yuta", "Child => Live(Dead(g))", "Child => Live(g)", "the two sides differ", [spec])
mutant(FRAME / "Direct.yuta", "fn frame(fs)", "fn frame(once fs)", "used differently", [spec])
mutant(FRAME / "Direct.yuta", "law layout(fs) {", "law layout(fs): frame(fs) == frame(fs) {", "the Spec says", [spec])
mutant(FRAME / "Direct.yuta", "law layout", "law other", "Frame has no other", [spec])

# The lending desk: two programs that keep different records.
desk = HERE / "Lending"
shared = [desk / "Spec.yuta", desk / "Promise.yuta"]
script = "Return(Lend(Lend(Lend(Open, Novel, Ann), Atlas, Bob), Novel, Cy), Novel)"
for part in ("Slots", "Slips"):
    accepts([*shared, desk / f"{part}.yuta"], "run", script,
            says="Closing(Free, Held(Bob), Back(Busy(Lent(Lent(Nil)), Cy), Ann))")
mutant(desk / "Slips.yuta", "(tear(s, b), Back(h, k))", "(s, Back(h, k))", "does not occur", shared)
mutant(desk / "Slips.yuta", "_ => Slip(r, c, m); }", "_ => r; }", "the two sides differ", shared)
mutant(desk / "Slots.yuta", "Held(k) => Closing(x, y, Busy(h, m)); };", "Held(k) => Closing(Held(m), y, Busy(h, m)); };", "the two sides differ", shared)

# A queue known only by the name of its state, and a user of it.
spec, client = QUEUE / "Spec.yuta", QUEUE / "Client.yuta"
accepts([spec, client])
for part in ("Chain", "Tagged"):
    accepts([spec, QUEUE / f"{part}.yuta", client], "two", "A", "B", says="Held(Held(End, A), B)")
    accepts([spec, QUEUE / f"{part}.yuta"], "start", says="<State>")
mutant(QUEUE / "Tagged.yuta", "Held(under(o, r), x)", "Held(under(x, r), o)", "the two sides differ", [spec], [client])
mutant(QUEUE / "Chain.yuta", "Chain(Held(r, x))", "Chain(r)", "the two sides differ", [spec], [client])
for body, reason in [
    ("fn look(s: State): Rest { match s { Chain(r) => r; } }", "not public"),
    ("fn make(r: Rest): State { Chain(r) }", "not public"),
    ("fn dup(s: State): (State, State) { (s, s) }", "exactly once"),
    ("fn drop(s: State): Page { A }", "exactly once"),
    ("law leak(x: Page): close(put(start, x)) == Held(End, x) { refl }", "the two sides differ"),
]:
    with tempfile.TemporaryDirectory() as d:
        user = pathlib.Path(d) / "User.yuta"
        user.write_text("Library User { use Queue; %s }" % body)
        rejects([spec, user], reason)
        rejects([spec, QUEUE / "Chain.yuta", user], reason)

# The ring buffer, against the slots of a plain array.
ring = [HERE / "Ring" / f"{n}.yuta" for n in ("Spec", "Rotation", "Proof")]
rows = list(cases())
p = subprocess.run([BIN, *ring, "--run", "run", "-"], capture_output=True, text=True, timeout=120,
                   input="".join(x + "\n" for _, _, x, _ in rows))
assert p.returncode == 0 and len(rows) == 278, p.stderr
for (n, k, x, state), got in zip(rows, p.stdout.splitlines(), strict=True):
    assert got == f"Live({state})", (n, k, x, got, state)
accepts(ring, "init", "More(More(One))", says="Ring(Z, S(S(Z)), Z, S(S(S(Z))), Empty, Empty, Nil)")
accepts(ring, "run", "Grow(Put(Begin, A))", says="Invalid(Ring(Z, Z, Z, Z, Snoc(Empty, A), Empty, Saved(Nil)))")
rejects(ring, "Zero is not a constructor of Script", "run", "Zero")
for old, new, reason in [
    ("S(b), w, t, Read", "S(b), t, w, Read", "type mismatch"),
    ("Snoc(q, x), w, Saved", "Snoc(Snoc(q, x), x), w, Saved", "type mismatch"),
    ("q, w, Refused(h, x));\n    }", "q, w, Miss(h));\n    }", "type mismatch"),
    ("Live(s) => Invalid(s)", "Live(s) => Live(s)", "the two sides differ"),
]:
    mutant(ring[1], old, new, reason, ring[:1], ring[2:])

# Unfinished programs. A hole shows what it may use and what it must give.
DRAFT = """Library Draft {
  data Nat { Zero; Suc(Nat); }
  type Cell { Cell(Nat); }
  type Two { Two(Cell, Cell); }
  fn add(a: Nat, b: Nat): Nat { match a { Zero => b; Suc(k) => ?step; } }
  law suc(a: Nat): add(Suc(Zero), a) == Suc(a) { refl }
  law zero(a: Nat): add(a, Zero) == a { match a { Zero => refl; Suc(k) => ?rest; } }
  law some(a: Nat): (b: Nat, add(Zero, b) == Suc(a)) { (?b, ?why) }
  fn both(a: Cell, b: Cell): Two { Two(?left, ?right) }
  fn pick(a: Cell, b: Cell): Two { Two(a, ?other) }
}"""


def draft(fill, *says, code=1, never=()):
    text = DRAFT
    for old, new in fill.items():
        assert old in text
        text = text.replace(old, new)
    with tempfile.TemporaryDirectory() as d:
        path = pathlib.Path(d) / "Draft.yuta"
        path.write_text(text)
        got, out = call([path])
    assert got == code and all(s in out for s in says) and not any(s in out for s in never), out


one = {"?step": "Suc(add(k, b))", "?rest": "rewrite zero(k); refl"}
some = {"?b": "Suc(a)", "?why": "refl"}
cells = {"?left": "b", "?right": "a", "?other": "b"}
draft({}, "unfinished", "zero(k): add(k, Zero) == k", "decided after the other holes",
      "?b == Suc(a)", "b: use it exactly once, here or in ?right", "a: used elsewhere", "b: use it exactly once here")
draft({"?step": one["?step"]}, "⊢ Suc(add(k, Zero)) == Suc(k)", never=["decided after"])
draft({"?step": "Suc(b)"}, "⊢ Suc(Zero) == Suc(k)")
draft({"?step": "b"}, "the two sides differ", never=["unfinished"])
draft({"?b": "Suc(a)"}, "⊢ Suc(a) == Suc(a)")
draft({"?left": "b"}, "a: use it exactly once here")
draft({"?left": "b", "?right": "b"}, "exactly once", never=["unfinished"])
draft({"  law suc": "  fn keep[T](x: T): T { ?kept }\n  law suc"}, "use it once to see them")
draft({"?b": "?step"}, "written twice")
draft({**one, **some, **cells}, "checked", code=0)
draft({**one, **some, **cells, "Suc(a) { refl }": "Suc(a) { ?last }"}, "unfinished", "⊢ Suc(a) == Suc(a)")

# A function that cannot be compared with its translation is not accepted.
draft({**one, **some, **cells, "  law suc": "  fn at_zero(f: Nat -> Nat): Nat { f(Zero) }\n"
       "  fn odd(a: Nat): Nat { at_zero(fn(x) { match x { Zero => a; Suc(k) => k; } }) }\n  law suc"}, "give this function a name")

# A Spec hole takes the same form. An Impl without its Proof is unfinished.
rejects(ring[:2], "nothing fills Circular.history")
rejects(ring[:2], "⊢ observe(init(c)) == Model(None, Nil)")
rejects(ring[:2], "nothing fills Circular.initial", "init", "One")

print("one language: passed")
