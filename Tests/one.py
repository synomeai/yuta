"""The single language for Spec, Impl and Proof: what it accepts, runs and rejects."""
import itertools
import pathlib
import subprocess
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
HERE = ROOT / "Examples"
BIN = ROOT / ".lake/build/bin/yuta"
EXCHANGEABLE = "exchangeable\nThe same remaining work gives the same answers if it type-checks in every version you move to."


def call(files, *run, timeout=120):
    words = ["run", *map(str, files), "--", *run] if run else map(str, files)
    p = subprocess.run([BIN, *words], capture_output=True, text=True, timeout=timeout)
    return p.returncode, (p.stdout + p.stderr).strip()


EQUIVALENT = """equivalent
the second from the first: no other law to prove
the first from the second: no other law to prove
This compares laws about the same operations. Whether an Impl of one fits the other was not checked."""
BESIDES = "This compares laws about the same operations. Whether an Impl of one fits the other was not checked; besides laws, these differ: %s"


def accepts(files, *run, says=None, timeout=120):
    code, out = call(files, *run, timeout=timeout)
    assert code == 0, (files, run, out)
    if not run and files[0] != "fill" and says is None:
        says = "checked"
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
        # 引数や主張を変えるときは仕様と部品を同時に変え、本体の誤りまで検査する。
        both = old.startswith(("fn tags(", "law next(", "law apart(", "fn one: Reach(")) or old in ("fn skip(x: Word", "e: a == S(b)", "No => Yes; Yes => No; }", "x: Never")
        bad.write_text(source.replace(old, new, -1 if both else 1))
        rejects([*before, bad, *after], reason)


WORDS, LAWS, DESK, COMPILER, TAPE, LOCAL, NEST = (HERE / f"{n}.yuta" for n in ("Words", "Laws", "Desk", "Compiler", "Count", "Local", "Nest"))
FRAME, QUEUE = HERE / "Frame", HERE / "Queue"

# One module at a time.
for f in (WORDS, LAWS, DESK, COMPILER, TAPE, LOCAL, NEST):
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
accepts([LOCAL], "lower", "1", "Cons(0, Cons(2, Nil))", says="Cons(1, Cons(1, Nil))")
accepts([LOCAL], "table", "Cons(1, Nil)", "Cons(0, Cons(2, Nil))",
        says="Cons(Cons(1, Cons(2, Nil)), Nil)")
accepts([COMPILER], "exec", "Push(1, Push(2, Sum(Halt)))", "Bottom",
        says="Top(3, Bottom)")
accepts([DESK], "clear", "Full(Cell(Ink), Full(Cell(Blank), Empty))",
        says="Full(Cell(Blank), Full(Cell(Blank), Empty))")

# A ghost value may be computed with where the result is a ghost too; nothing of it is there at run time.
with tempfile.TemporaryDirectory() as d:
    path = pathlib.Path(d) / "Case.yuta"
    path.write_text("""Spec Case {
  data Nat { Zero; Suc(Nat); }
  fn pred(n: Nat): Nat { match n { Zero => Zero; Suc(k) => k; } }
  fn keep(ghost p: Nat, n: Nat): Nat { n }
  fn outer(ghost p: Nat, n: Nat): Nat { keep(pred(p), n) }
}""")
    accepts([path], "outer", "Suc(Zero)", "Suc(Zero)", says="Suc(Zero)")

# A part of a tuple that is only an index does not make the tuple a resource.
with tempfile.TemporaryDirectory() as d:
    path = pathlib.Path(d) / "Parts.yuta"
    parts = "Spec Parts { data Nat { 0; S(Nat) = 1; } type R { R(Nat); } } Proof Check : Parts { %s }"
    for said in ("law ex(n: Nat): (index m: Nat, index r: R, m == n) { (n, R(n), refl) }",
                 "law ex(n: Nat): (index q: R, index r: R, n == n) { (R(n), R(n), refl) }",
                 "law ex(n: Nat): (index m: Nat, r: R, m == n) { (n, R(n), refl) }",
                 "fn ex(n: Nat): (index m: Nat, index r: R, Nat) { (n, R(n), n) } fn twice(p: (index r: R, Nat)): (Nat, Nat) { let (r, n) = p; (n, n) }"):
        path.write_text(parts % said)
        accepts([path], says="checked")
    # A resource that is no index is still used once.
    path.write_text(parts % "fn twice(p: (index m: Nat, r: R, Nat)): (R, R) { let (m, r, n) = p; (r, r) }")
    rejects([path], "does not use every value as declared")
    path.write_text(parts % "fn out(p: (index r: R, Nat)): R { let (r, n) = p; r }")
    rejects([path], "does not use every value as declared")

# Passing a computed value to a reusable input. Both ways of moving the
# consumption outside that input are checked as complete programs.
with tempfile.TemporaryDirectory() as d:
    path = pathlib.Path(d) / "Restore.yuta"
    restore = """Spec Restore {
  data Page { A; B; }
  data Rest { End; Held(Rest, Page); }
  type State { Mk(Rest); }
  fn start: State { Mk(End) }
  fn put(s: State, x: Page): State { match s { Mk(r) => Mk(Held(r, x)); } }
  fn save(s: State): Rest { match s { Mk(r) => r; } }
  fn load(r: Rest): State { match r { End => start; Held(q, x) => put(load(q), x); } }
  fn go(s: State): State { %s }
}"""
    for expr, place in [("load(save(s))", "parameter r"), ("let r = save(s); load(r)", "'let' binding r")]:
        path.write_text(restore % expr)
        rejects([path], f"a value computed from s goes to {place}, which may be used many times. Use 'match' on the value first.\n")
    path.write_text(restore % "match save(s) { End => load(End); Held(q, x) => load(Held(q, x)); }")
    accepts([path], says="checked")
    path.write_text(restore.replace("load(r:", "load(once r:") % "load(save(s))")
    rejects([path], "sharing requires evidence")
    simple = restore.replace("put(load(q), x)", "Mk(Held(q, x))").replace("load(r:", "load(once r:")
    for expr in ("load(save(s))", "let once r = save(s); load(r)"):
        path.write_text(simple % expr)
        accepts([path], says="checked")

# Wrong programs and wrong proofs.
for path, old, new, reason in [
    (WORDS, "_ => Bad;", "", "no case for Open"),
    (WORDS, "Ok(w)", "w", "type mismatch"),
    (WORDS, "rev(r, Cons(t, done))", "rev(a, Cons(t, done))", "only on a part"),
    (WORDS, "fn skip(x: Word", "fn skip(once x: Word", "exactly once"),
    (WORDS, "rewrite join_nil(r); ", "", "the two sides differ"),
    (WORDS, "data Token {", "data Token { Open;", "repeats a constructor"),
    (COMPILER, "Top(add(a, b), r)", "Top(add(b, a), r)", "the two sides differ"),
    (COMPILER, "exec(k, Top(n, s))", "exec(k, s)", "the two sides differ"),
    (COMPILER, "rewrite correct(b, Sum(k), Top(value(a), s));", "", "the two sides differ"),
    (LAWS, "S(m) => not_odd(m); }", "S(m) => not_even(m); }", "type mismatch"),
    (LAWS, "Fork(ts) => flips_count(ts)", "Fork(ts) => refl", "the two sides differ"),
    (LAWS, "S(m) => odd(m); }", "S(m) => No; }", "type mismatch"),
    (LAWS, "Sucs(m, m, le_refl(m))", "Zeros(S(m))", "expected"),
    (LAWS, "Fork(Trees); }", "Fork(Trees); Twig(Trees -> Nat); }", "may hold Tree itself"),
    (DESK, "Full(write(c, Blank), clear(r))", "clear(r)", "exactly once"),
    (TAPE, "Mark(r) => rewrite end(r); refl", "Mark(r) => refl", "the two sides differ"),
    (TAPE, "sizes(t, t))", "sizes(t, Blank))", "type mismatch"),
    (LOCAL, "e: a == S(b)", "e: a == b", "no case for refl"),
    (LOCAL, "No => Yes; Yes => No; }", "No => No; Yes => No; }", "the two sides differ"),
    (LOCAL, "x: Never", "x: Bit", "no cases"),
    (DESK, "write(d, p)", "write(c, p)", "exactly once"),
    (DESK, "type Slots {", "data Box { Box(Cell); } type Slots {", "holds a resource"),
]:
    mutant(path, old, new, reason)

# Two fillers of one Spec, in either position.
spec = FRAME / "Spec.yuta"
accepts([spec], says="checked, open: Frame.frame, Frame.layout")
for part in ("Direct", "Routed"):
    accepts([spec, FRAME / f"{part}.yuta"], says="checked")
    accepts([spec, FRAME / f"{part}.yuta"], "frame", "Then(Then(None, Child), Erased)", says="Dead(Live(Dead(Outer)))")
accepts([spec, FRAME / "Direct.yuta", FRAME / "Routed.yuta"], says="checked, open: Frame.frame, Frame.layout")
# A proof can refer to its other laws, independently of file order.
with tempfile.TemporaryDirectory() as d:
    put = lambda name, text: (pathlib.Path(d, name).write_text(text), pathlib.Path(d, name))[1]
    q = put("q", "Spec Q { data B { L; H; } fn f: B; fn g: B; law a: f == L; law b: f == L; }")
    i = put("i", "Impl I : Q { fn f { L } fn g { H } }")
    p = put("p", "Proof P : Q(I) { law b { a } law a { refl } }")
    for files in itertools.permutations([q, i, p]):
        accepts(files, says="checked")
    p.write_text("Proof P : Q(I) { law a { b } law b { a } }")
    rejects([q, i, p], "calls itself through others")
mutant(FRAME / "Direct.yuta", "Child => Live(Dead(g))", "Child => Dead(Live(g))", "the two sides differ", [spec])
mutant(FRAME / "Direct.yuta", "Child => Live(Dead(g))", "Child => Live(g)", "the two sides differ", [spec])
mutant(FRAME / "Direct.yuta", "fn frame(fs)", "fn frame(once fs)", "used differently", [spec])
mutant(FRAME / "Direct.yuta", "law layout(fs) {", "law layout(fs): frame(fs) == frame(fs) {", "the Spec says", [spec])
mutant(FRAME / "Direct.yuta", "law layout", "law other", "ByDirect: nothing fills Frame.layout", [spec])
mutant(FRAME / "Direct.yuta", "law layout", "law other(fs) { refl } law layout", "Frame has no other", [spec])

# A box for every type, filled at types that only its user has.
box = [HERE / "Box" / f"{n}.yuta" for n in ("Spec", "Twice", "Client")]
accepts([box[0], box[2]], says="checked, open: Box.Box, Box.wrap, Box.open, Box.opens")
accepts(box, says="checked")
accepts(box, "through", "Coin(Yes)", says="Coin(Yes)")
accepts(box, "deep", "Yes", says="No")
accepts(box, "keep", "Coin(Yes)", says="(<Box>, No)")
mutant(box[1], "=> x; }", "=> open(b); }", "open", [box[0]], [box[2]])
mutant(box[2], "rewrite opens(flip(b));", "", "the two sides differ", [box[0]])
accepts([NEST], "steps", "1", says="1")
accepts([NEST], "count", "Node(Yes, Cons(Node(No, Nil), Nil))", says="(2, 2)")
mutant(NEST, "rewrite sames(r, n); ", "", "this rewrite leaves the goal as it is")
mutant(NEST, "fn tags(a: List[Nat], b: List[Bit]): List[(Nat, Bit)]", "fn tags(a: List[Nat], b: List[Bit]): List[(Bit, Nat)]", "type")

# A queue known only by the name of its state, and a user of it.
spec, client = QUEUE / "Spec.yuta", QUEUE / "Client.yuta"
accepts([spec, client], says="checked, open: Queue.State, Queue.start, Queue.put, Queue.close, Queue.starts, Queue.puts")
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
        user.write_text("Spec User { use Queue; } Proof Try : User { use Queue; %s }" % body)
        rejects([spec, user], reason)
        rejects([spec, QUEUE / "Chain.yuta", user], reason)

# The smaller programs, each with answers that the previous yuta also gave.
for name, runs in {
    "Data/Bits": [("length", "PutOn(PutOff(End))", "2")],
    "Data/List": [("swapFirst", "Cons(On, Cons(Off, Cons(On, Nil)))", "Cons(Off, Cons(On, Cons(On, Nil)))"),
                  ("mark", "Cons(Off, Nil)", "Cons(On, Cons(Off, Nil))")],
    "Data/Nat": [("oddNumber", "2", "5"),
                 ("predecessor", "0", "0")],
    "Data/Spine": [("fromList", "Cons(On, Cons(Off, Nil))", "Node(Empty, On, Node(Empty, Off, Empty))")],
    "Data/Tree": [("rotateRight", "Node(Node(Empty, Off, Empty), On, Empty)", "Node(Empty, Off, Node(Empty, On, Empty))"),
                  ("mirror", "Node(Node(Empty, Off, Empty), On, Empty)", "Node(Empty, On, Node(Empty, Off, Empty))")],
    "Switch": [("run", "Read(Toggle(From(WasOff)))", "SawOn(TurnedOn(WasOff))")],
    "History": [("run", "Get(Put(Put(F0(A, B), C), A))", "End(One1(B), Read(Refused(Refused(Nil, C), A), A))"),
                ("retry", "Put(F0(A, B), C)", "End(Full1(C, B), Saved(Read(Retried(Nil), A)))")],
    "Traversal": [("copy", "Fork(Leaf(Red), Leaf(Blue))", "Done(Fork(Leaf(Red), Leaf(Blue)))")],
    "Shelf": [("run", "Return(Prev(Lend(Next(Lend(Open, Ann)), Bob)))",
               "At(Edge, Free, Then(Edge, Held(Bob)), Back(Lent(Lent(Nil)), Ann))")],
    "Generic": [], "Handler": [], "Guarded": [],
}.items():
    accepts([HERE / f"{name}.yuta"], says="checked")
    for f, x, out in runs:
        accepts([HERE / f"{name}.yuta"], f, x, says=out)
mutant(HERE / "Data/Tree.yuta", "Node(b, y, c)", "Node(c, y, b)", "the two sides differ")
mutant(HERE / "Traversal.yuta", "Done(Fork(l, r))", "Done(Fork(r, l))", "the two sides differ")
mutant(HERE / "Shelf.yuta", "Next(q) => match walk(q)", "Next(q) => match walk(p)", "only on a part")

# The checked types determine instance names and the positions of erased
# fields, even inside another constructor or a dependent pair.
with tempfile.TemporaryDirectory() as d:
    path = pathlib.Path(d, "View.yuta")
    path.write_text("""Spec View {
  data Nat { 0; S(Nat) = 1; }
  data Box { Box(index n: Nat, Nat); }
  data Wrap[X] { Wrap(X); }
  data Item { Item(Wrap[Nat], Wrap[Box]); }
  fn nested(n: Nat): Item { Item(Wrap(n), Wrap(Box(n, n))) }
  fn right(n: Nat): (index i: Nat, Wrap[Box]) { (n, Wrap(Box(n, n))) }
  fn both(n: Nat): (Box, Nat) { (Box(n, n), n) }
  fn two(n: Nat): (Wrap[Nat], Wrap[Box]) { (Wrap(n), Wrap(Box(n, n))) }
}
""")
    accepts([path], "both", "3", says="(Box(_, 3), 3)")
    accepts([path], "two", "3", says="(Wrap(3), Wrap(Box(_, 3)))")
    accepts([path], "nested", "3", says="Item(Wrap(3), Wrap(Box(_, 3)))")
    accepts([path], "right", "3", says="(_, Wrap(Box(_, 3)))")

# A missing definition outside the call does not prevent normalization.
# A branch that mentions it still needs the original open-module semantics.
with tempfile.TemporaryDirectory() as d:
    path = pathlib.Path(d, "OpenCases.yuta")
    path.write_text("""Spec OpenCases {
 data Nat { 0; S(Nat) = 1; }
 data Box { Box(index n: Nat, Nat); }
 fn missing(n: Nat): Nat;
 fn pending(n: Nat): Nat { missing(n) }
 fn choose(n: Nat): Nat { match n { 0 => 0; S(k) => missing(k); } }
 fn nested(n: Nat): (index i: Nat, Box) { (n, Box(n, n)) }
 fn higher(n: Nat): Nat -> Nat { fn(m) { S(m) } }
 fn masked(n: Nat): Box { Box(missing(n), n) }
 fn stuck(n: Nat): Box { Box(n, missing(n)) }
 fn left(n: Nat): (Nat, Nat -> Nat) { (missing(n), higher(n)) }
 fn right(n: Nat): (Nat -> Nat, Nat) { (higher(n), missing(n)) }
 fn next(n: Nat): Nat { S(n) }
 fn apply(n: Nat): Nat { next(next(n)) }
}
""")
    accepts([path], "apply", "3", says="5")
    accepts([path], "nested", "3", says="(_, Box(_, 3))")
    accepts([path], "choose", "0", says="0")
    rejects([path], "the result does not exist at run time", "pending", "1")
    rejects([path], "the result does not exist at run time", "choose", "1")
    rejects([path], "the result is a function", "higher", "1")
    accepts([path], "masked", "2", says="Box(_, 2)")
    rejects([path], "the result does not exist at run time", "stuck", "2")
    rejects([path], "the result does not exist at run time", "left", "2")
    rejects([path], "the result is a function", "right", "2")

    # An open module can return a branching value through the shared normalizer.
    path.write_text("""Spec Trees {
  data Tree { Leaf; Node(Tree, Tree); }
  fn missing: Tree;
  fn copy(t: Tree): Tree { t }
}""")
    tree = "Node(Leaf, Leaf)"
    for _ in range(14):
        tree = f"Node({tree}, Leaf)"
    accepts([path], "copy", tree, says=tree)

# Calls on deeper parts: they run, and a call on the whole value or a wrong law is refused.
DEEP = HERE / "Deep.yuta"
for run, says in [
    (("half", str(7)), str(3)),
    (("fib", str(9)), str(34)),
    (("minus", str(7), str(3)), str(4)),
    (("paired", "Cons(0, Cons(1, Cons(0, Nil)))"), "Cons((0, 1), Nil)"),
    (("size", "Node(0, Grow(Node(0, Bare), Bare))"), str(2)),
]:
    accepts([DEEP], *run, says=says)
mutant(DEEP, "S(half(k)); } }", "S(half(S(S(k)))); } }", "only on a part")
mutant(DEEP, "S(half(k)); } }", "S(half(S(k))); } }", "the two sides differ")
mutant(DEEP, "law next(k: Nat): fib(S(S(k))) == add(fib(S(k)), fib(k))", "law next(k: Nat): fib(S(S(k))) == add(fib(k), fib(k))", "the two sides differ")
mutant(HERE / "Guarded.yuta", "Denied => State(t, b);", "Denied => match b { Buffer(l, r) => State(t, Buffer(r, r)); };", "the two sides differ")
mutant(HERE / "Guarded.yuta", "erase t: Ticket, once b", "t: Ticket, once b", "as declared")
mutant(HERE / "Handler.yuta", "Refused(u) => once_(u, submit);", "Refused(u) => Done;", "as declared")
mutant(HERE / "Generic.yuta", "(y, z, x) }", "(y, y, x) }", "the two sides differ")

# A Spec whose laws say what may happen, and three programs that choose differently.
policy = HERE / "Policy"
for part in ("High", "Low", "Recent"):
    accepts([policy / "Spec.yuta", policy / f"{part}.yuta"], says="checked")
mutant(policy / "High.yuta", "(S0, Take) => (Got1, S2)", "(S0, Take) => (Busy, S0)", "type mismatch", [policy / "Spec.yuta"])

# Two programs for one Spec, and one that is not finished.
form = HERE / "Format"
for part in ("Direct", "Rebuild"):
    files = [form / "Spec.yuta", form / f"{part}.yuta"]
    accepts(files, "upgrade", "Cons(V1, Cons(Data, Nil))", says="Ok(Cons(V2, Cons(Data, Nil)))")
    accepts(files, "upgrade", "Cons(V2, Nil)", says="Err(Unknown, Cons(V2, Nil))")
code, out = call([form / "Spec.yuta", form / "Draft.yuta"])
assert code == 1 and out.startswith("unfinished") and out.count(": ?rest") == 1, out

# Users that know only the laws of what they use.
sort = HERE / "Sort"
accepts([sort / "Spec.yuta", sort / "Order.yuta"], says="checked, open: Cells.left, Cells.middle, Cells.right, Cells.lefts, Cells.middles, Cells.rights")
accepts([sort / f"{n}.yuta" for n in ("Spec", "Direct", "Order")], "arrange", "Quad(High, Low, High, Low)",
        says="Quad(Low, Low, High, High)")
mutant(sort / "Order.yuta", "left(middle(right(left(middle(left(r))))))", "left(middle(right(left(middle(r)))))",
       "this rewrite leaves the goal as it is", [sort / "Spec.yuta"])
mutant(sort / "Direct.yuta", "Quad(Low, High, c, d); _", "Quad(High, Low, c, d); _", "the two sides differ",
       [sort / "Spec.yuta"], [sort / "Order.yuta"])
machine = HERE / "Machine"
accepts([machine / "Spec.yuta"], says="checked, open: Machine.Op, Machine.State, Machine.Model, Machine.begin, Machine.step, Machine.view, Machine.start, Machine.next, Machine.begins, Machine.steps")
accepts([machine / "Spec.yuta", machine / "Counter.yuta"], says="checked")
mutant(machine / "Counter.yuta", "Clear => Cell(0)", "Clear => Cell(n)", "the two sides differ", [machine / "Spec.yuta"])

# Retry a login. An old OK or failure leaves the second check pending.
notes = sorted((HERE / "Notes").glob("*.yuta"))
for answer in ("OK(Ann)", "Failed"):
    accepts(notes, "demo", answer, "B(End)",
            says="(Ask(1, Check(Ann, A(End))), (Ask(2, Check(Ann, B(End))), (Quiet(Checking(Ann)), "
                 "(Say(Welcome(Ann)), (Ask(3, Load(Ann)), Say(Page(Ann, B(End))))))))")

# A list at a hidden type stays one type once the hole is filled.
LISTS = """Spec S { data List[T] { Nil; Cons(T, List[T]); } data Op; fn one: Op; fn all: List[Op];
  fn same(x: List[Op]): List[Op]; law ones: all == Cons(one, Nil); law sames(x: List[Op]): same(x) == x; }
Impl I : S { data Op { A; } fn one { A } fn all { Cons(A, Nil) } fn same(x) { x } }
Proof P : S(I) { law ones { refl } law sames(x) { refl } }
Spec U { use S; fn two: List[Op] { Cons(one, same(all)) }
} Proof ByU : U { use S; law known: two == Cons(one, Cons(one, Nil)) { rewrite sames(all); rewrite ones; refl } }"""
with tempfile.TemporaryDirectory() as d:
    path = pathlib.Path(d) / "Lists.yuta"
    path.write_text(LISTS)
    accepts([path], "two", says="Cons(<Op>, Cons(<Op>, Nil))")

# A larger set of members changes one line of the Spec and no proof.
loans = HERE / "Loans"
with tempfile.TemporaryDirectory() as d:
    path = pathlib.Path(d) / "Spec.yuta"
    text = (loans / "Spec.yuta").read_text()
    path.write_text(text.replace("data Member { Ann; Bob; Cy; }", "data Member { Visitor; After(Member); }"))
    for part in ("Shelf", "Slips"):
        accepts([path, loans / f"{part}.yuta", loans / "Promises.yuta"], says="checked")

# Nothing follows from a value of a hidden type, whichever way it is matched.
HIDDEN = """Spec Q { type State; data Page; data N { Z; O; } data Never { } fn page: Page; }
Spec U { use Q; data Box { Box(Page); } data L[T] { Nil; Cons(T, L[T]); } } Proof ByU : U { use Q; %s }"""
with tempfile.TemporaryDirectory() as d:
    path = pathlib.Path(d) / "Hidden.yuta"
    for body, reason in [
        ("law bad(once s: State): Z == O { match s { } }", "not public"),
        ("law bad(p: Page): Z == O { match p { } }", "not public"),
        ("law bad(p: Page): Z == O { match p as e { } }", "not public"),
        ("law bad(b: Box): Z == O { match b { Box(p) => match p { }; } }", "not public"),
        ("law bad[T](x: T): Z == O { match x { } }", "not public"),
        ("law bad(p: Page): Z == O { match p { X => ?a; } }", "not public"),
        ("law bad(p: Page): Z == O { match p { X => bad(p); } }", "not public"),
        ("law bad(p: Page): Z == O { match p { X(q) => bad(q); } }", "not public"),
        ("law bad[T](x: T): Z == O { match x { X(y) => bad(y); } }", "not public"),
        ("law bad(once s: State): Z == O { match s { X(t) => bad(t); } }", "not public"),
        ("fn no(p: Page): Never { match p { X(q) => no(q); } }", "not public"),
        ("law a(p: Page): Z == O { match p { X(q) => b(q); } } law b(p: Page): Z == O { match p { X(q) => a(q); } }", "not public"),
        ("law bad(p: Page): Z == O { match p { } }", "not public"),
        ("law bad(p: Page, h: p == page): Z == O { match h { } }", "no case for refl"),
    ]:
        path.write_text(HIDDEN % body)
        rejects([path], reason)

# A proof is never run, so it may use a single-use value any number of times.
# Functions keep the count, and may not lean on a proof that did not.
COUNT = """Spec Q { data N { Z; O; } data V(n: N) { V: V(Z); } type State; fn st: State; fn g(s: State): State; fn v(s: State): N;
  law a(once s: State): v(g(s)) == Z; %s }
Impl I : Q { type State { A; B(State); } fn st { A } fn g(s) { B(s) } fn v(s) { match s { A => Z; B(r) => v(r); } } }
Proof P : Q(I) { law zero(index s: State): v(s) == Z { match s { A => refl; B(r) => zero(r); } }
  law a(s) { let e = zero(s); zero(s) } %s }
Spec U { use Q; type C { C; D(C); } fn size(c: C): N { match c { C => Z; D(r) => size(r); } }
} Proof ByU : U { use Q; law none(index c: C): size(c) == Z { match c { C => refl; D(r) => none(r); } }
  law both(once s: State): (v(g(s)) == Z, v(g(s)) == Z) { (a(s), a(s)) }
  law on(index s: State): v(g(g(s))) == Z { let (x, y) = both(g(s)); y }
  fn go: N { v(g(st)) } %s }"""
PUB = "law pub(index s: State): v(g(s)) == Z;"
with tempfile.TemporaryDirectory() as d:
    path = pathlib.Path(d) / "Count.yuta"
    path.write_text(COUNT % ("", "", ""))
    accepts([path], "go", says="Z")
    path.write_text(COUNT % (PUB, "law pub(s) { zero(s) }", ""))
    accepts([path], "go", says="Z")
    for spec_, proof, body, reason in [
        ("", "", "law bad(index c: C): Z == O { match c { C => refl; D(r) => bad(r); } }", "the two sides differ"),
        ("", "", "law bad(index c: C): Z == O { match c { C => bad(c); D(r) => bad(r); } }", "depends on itself"),
        ("", "", "law bad(index c: C): Z == O { match c { D(r) => bad(r); } }", "no case for C"),
        ("", "", "law bad(index s: State): Z == O { match s { } }", "not public"),
        ("", "", "law bad(index s: State): (v(s) == Z, v(s) == O) { (a(s), a(s)) }", "type mismatch"),
        ("", "", "fn dup(c: C): (C, C) { (c, c) }", "exactly once"),
        ("", "", "fn drop(c: C): N { Z }", "exactly once"),
        ("", "", "fn cast(index c: C, x: V(size(c))): V(Z) { rewrite <- none(c); x }", "only laws may use it"),
        ("", "", "law via(index c: C): size(c) == Z { none(c) } fn cast(index c: C, x: V(size(c))): V(Z) { rewrite <- via(c); x }", "only laws may use it"),
        ("", "", "fn cast(once s: State, x: V(v(g(s)))): V(Z) { rewrite <- a(s); x }", "only laws may use it"),
        # Types that differ in how often an argument is used are not shown alike.
        ("", "", "law same(k: (once s: State) -> N, l: State -> N): k == l { refl }", "(index x2: State) -> N"),
        (PUB, "law pub(s) { zero(s) }", "fn cast(index s: State, x: V(v(g(s)))): V(Z) { rewrite <- pub(s); x }", "only laws may use it"),
    ]:
        path.write_text(COUNT % (spec_, proof, body))
        rejects([path], reason)

# 法則の型が等式や空の型でも、関数の値には使えない。
GIVES = """Spec S { data B { A; Z; } data No { } data H; data P(b: B) { P: P(A); }
  law pick: B; law held: P(A); law hidden: H; law same(b: B, h: b == A): A == b;
  law no(b: B, h: b == A, k: b == Z): No;
  law via: P(A); law one: pick == pick; law any[T](x: T): T; %s }"""
GIVEN = """Impl I : S { data H { U; } }
Proof Q : S(I) { law pick { A } law held { P } law hidden { U } law same(b, h) { rewrite h; refl }
  law no(b, h, k) { match b { A => match k { }; Z => match h { }; } }
  law via { held } law one { refl } law any[T](x) { x } }"""
with tempfile.TemporaryDirectory() as d:
    path = pathlib.Path(d) / "Gives.yuta"
    for body, reason in [
        ("", "checked"),
        ("fn f(x: B, h: x == A, p: P(x)): P(A) { rewrite <- h; p }", "checked"),
        ("fn f(x: B, h: x == A, p: P(x)): P(A) { rewrite same(x, h); p }", "only laws may use it"),
        ("fn f(x: B, h: x == A, k: x == Z): B { match no(x, h, k) { } }", "only laws may use it"),
        ("fn f(p: P(pick)): P(pick) { p }", "checked"),
        ("fn f: B { pick }", "uses the law pick"),
        ("fn f: (B, B) { (A, pick) }", "uses the law pick"),
        ("fn f(b: B): B { match b { A => pick; Z => A; } }", "uses the law pick"),
        ("fn f: P(A) { held }", "uses the law held"),
        ("fn f: H { hidden }", "uses the law hidden"),
        ("fn f(b: B): B { any(b) }", "uses the law any"),
        ("fn f: B { g } fn g: B { pick }", "uses the law pick"),
    ]:
        for given in ("", GIVEN):
            path.write_text(GIVES % body + given)
            code, out = call([path])
            if code == 0:
                assert out == ("checked" if given else "checked, open: S.H, S.pick, S.held, S.hidden, S.same, S.no, S.via, S.one, S.any"), out
            assert reason in out and (code == 0) == (reason == "checked"), (body, given, out)
    # An input is a program as well.
    path.write_text(GIVES % "fn echo(b: B): B { b } fn at(b: B, h: b == A): B { b }" + GIVEN)
    accepts([path], "echo", "A", says="A")
    accepts([path], "at", "A", "refl", says="A")
    rejects([path], "the input", "at", "A", "same(A, refl)")
    rejects([path], "the input uses the law pick", "echo", "pick")

# What fills a type hole has the usage and the indices that its users were told.
FILL = "Spec Q { data N { Z; S(N); } data M { Y; } data P(n: N); type R; } %s Spec U { use Q; fn two(index n: N, p: P(n)): N { Z } }"
with tempfile.TemporaryDirectory() as d:
    path = pathlib.Path(d) / "Fill.yuta"
    for body, reason in [
        ("data P(n: N) { A(index n: N): P(n); } data R { B; }", "checked"),
        ("type P(n: N) { A(index n: N): P(n); } type R { B; }", "cannot fill it"),
        ("data P(m: M) { A(index m: M): P(m); } type R { B; }", "indices"),
        ("data P { A; } type R { B; }", "indices"),
    ]:
        path.write_text(FILL % ("Impl I : Q { %s }" % body))
        code, out = call([path])
        assert (out == "checked" if code == 0 else reason in out) and (code == 0) == (reason == "checked"), (body, out)

# Type parameters: checked once, at types nobody knows.
FLIP = """Spec Flip { fn flip[T, U](p: (T, U)): (U, T);
  law back[T, U](x: T, y: U): flip(flip((x, y))) == (x, y); }
Impl Open : Flip { fn flip[T, U](p) { let (x, y) = p; (y, x) } }
Proof Both : Flip(Open) { law back[T, U](x, y) { refl } }"""
with tempfile.TemporaryDirectory() as d:
    path = pathlib.Path(d) / "Flip.yuta"
    for old, new, reason in [
        ("", "", "checked"),
        ("(y, x) }", "(x, y) }", "type mismatch"),
        ("(y, x) }", "(y, y) }", "type mismatch"),
        ("Impl Open", "Spec Pair { fn dup[T](x: T): (T, T) { (x, x) } } Impl Open", "checked"),
        ("Impl Open", "Spec Pair { data N { Z; } fn odd[T](x: T): N { x } } Impl Open", "type mismatch"),
        ("Impl Open", "Spec Pair { data N { Z; O; } } Proof ByPair : Pair { law odd[T](x: T): Z == O { refl } } Impl Open", "the two sides differ"),
    ]:
        path.write_text(FLIP.replace(old, new) if old else FLIP)
        code, out = call([path])
        assert (out == "checked" if code == 0 else reason in out) and (code == 0) == (reason == "checked"), (new, out)

# What a name means: a name with type arguments is a declaration, and types and values do not hide each other.
NAMES = "Spec M { data N { Z; S(N); } data L[A] { E; C(A, L[A]); } %s }"
with tempfile.TemporaryDirectory() as d:
    path = pathlib.Path(d) / "Names.yuta"
    for body, run, says in [
        ("fn half(n: N): (N, N) { match n { Z => (Z, Z); S(k) => (k, match half(k) { (a, b) => S(b); }); } }",
         ("half", "S(S(Z))"), "(S(Z), S(S(Z)))"),
        ("fn f[A](n: N, x: A): N { match n { Z => Z; S(k) => { let f: N = k; S(f[A](k, x)) }; } } fn g(n: N): N { f(n, E[N]) }",
         ("g", "S(S(Z))"), "S(S(Z))"),
        ("fn g(x: L[(n: N, N)]): N { match x { E => Z; C(p, r) => match p { (a, b) => b; }; } }",
         ("g", "C((Z, S(Z)), E)"), "S(Z)"),
    ]:
        path.write_text(NAMES % body)
        accepts([path], says="checked")
        accepts([path], *run, says=says)
    path.write_text(NAMES % "data P[a] { P(x: a); }")
    rejects([path], "type parameter a must start with a capital letter")
    for text in ("Spec q { }", "Spec Q { use q; }", "Spec S { } Impl i : S { }", "Spec S { } Impl I : s { }", "Spec S { } Impl I : S { } Proof P : S(i) { }"):
        path.write_text(text)
        rejects([path], " must start with a capital letter")
    # A part of a pair that is not used still has to end.
    path.write_text(NAMES % ("fn test(x: N, y: N): N { match x { Z => Z; "
                             "S(j) => { let (_, h) = (test(j, y), test(j, test(x, y))); h }; } }"))
    rejects([path], "test may call itself only on a part of the value it matches first")
    # A number is read as constructors, so no variable has the name of one.
    for body in ("fn f(Z: N): N { Z }", "Spec Q { fn f(n: N): N; } Impl I : Q { fn f(n) { let g = fn(Z: N) { Z }; g(n) } }",
                 "fn f(n: N): N { match n as Z { _ => n; } }", "fn f(p: (Z: N, N)): N { Z }", "fn f(n: N): (N, N) { (Z: n, n) }",
                 "fn f(g: (Z: N) -> N): N { g(Z) }", "data D { D(Z: N); }"):
        path.write_text(NAMES % body if "Impl" not in body else "Spec L { data N { Z; S(N); } } " + body)
        rejects([path], "variable Z must start with a small letter")
    # `_` gives no name. As the name of a law it hid a recursion that does not end.
    for body in ("law _(n: N): S(n) == Z { _(n) }", "fn _(n: N): N { n }", "fn f(_: N): N { _ }", "data D { D(_); }", "fn f: (N, N) { (_, Z) }"):
        path.write_text(NAMES % body)
        rejects([path], "_ stands for no name")
    path.write_text(NAMES % "fn at(g: (_: N, _: N) -> N): N { g(Z, Z) } fn f(_: N, _: N): N { at(fn(_, _) { S(Z) }) }")
    accepts([path], "f", "Z", "Z", says="S(Z)")
    # A recursion has no equation, and `e` is not the law outside.
    path.write_text(NAMES % "} Proof ByM : M { law e: Z == Z { refl } law l(n: N): Z == Z { match n as e { Z => e; S(k) => { let h = l(k); e }; } }")
    rejects([path], "there is no equation e here")
    # Two versions differ in `f[T]`, beside a variable `f`.
    old, new = (pathlib.Path(d) / f"{n}.yuta" for n in ("Old", "New"))
    for p, x in ((old, "Z"), (new, "S(Z)")):
        p.write_text("Spec A { data N { Z; S(N); } fn f[T]: N { %s } fn g(f: N): N { f[N] } law l(x: N): g(x) == Z; }" % x)
    out = subprocess.run([BIN, "compare", old, "--", new], capture_output=True, text=True, timeout=60).stdout
    assert out.startswith("weaker") and "l is false" in out, out
    # What is compared is what a declaration means: not the names of its variables, nor `P.B` for `B`.
    old.write_text("Spec P { data B { L; H; } fn get: B; fn at(x: B): B; law l(x: B): at(x) == get; }")
    new.write_text("Spec P { data B { L; H; } fn get: P.B; fn at(y: P.B): B; law l(z: B): P.at(z) == P.get; }")
    impl = path.with_name("Impl.yuta")
    impl.write_text("Impl I : P { fn get { L } fn at(x) { L } } Proof R : P(I) { law l(x) { refl } }")
    path.write_text("Proof M : Exchange { law get_same { refl } law at_same(x) { refl } }")
    accepts(["compare", old, "--", new], says=EQUIVALENT)
    accepts(["exchange", old, impl, "--", new, impl, "--", path], says=EXCHANGEABLE)
    for get in ("get", "P.get"):
        old.write_text(f"Spec P {{ data B {{ L; H; }} fn get: B; law l: {get} == H; }}")
        out = subprocess.run([BIN, "fill", old], capture_output=True, text=True, timeout=60).stdout
        assert "fn get { H }" in out, out
    # Neither is a value that the name of a type hides, nor a law about names that mean nothing.
    for f, g in (("B", "x: B"), ("x: B", "y: B"), ("P.B", "B")):
        for p, x in ((old, f), (new, g)):
            p.write_text("Spec P { data B { B; H; } fn f(%s): B { B } fn g(b: B): B; law l: g(H) == f(H); }" % x)
        accepts(["compare", old, "--", new], says=EQUIVALENT)
    old.write_text("Spec P { data B { B; H; } fn f(B): B { B } fn g(b: B): B; law l: g(H) == f(H); }")
    new.write_text("Spec P { data B { B; H; } fn f(x: B): B { x } fn g(b: B): B; law l: g(H) == f(H); }")
    out = subprocess.run([BIN, "compare", old, "--", new], capture_output=True, text=True, timeout=60).stdout
    assert out.startswith("incomparable"), out
    for law in ("miss == miss", "Miss == Miss", "B(B) == B"):
        old.write_text("Spec P { data B { B; H; } law l: %s; }" % law)
        rejects(["compare", old, "--", old], "")
    # A function that only one of them has does not follow from the other.
    old.write_text("Spec P { data B { L; H; } fn f(b: B): B; law l(b: B): f(b) == b; }")
    new.write_text("Spec P { data B { L; H; } fn f(b: B): B; fn g(b: B): B; law l(b: B): f(b) == b; }")
    accepts(["compare", old, "--", new], says="weaker: the first Spec gives less\nthe second from the first: it has no g\nthe first from the second: no other law to prove\n" + BESIDES % "P.g")
    accepts(["compare", new, "--", old], says="stronger: the first Spec gives more\nthe second from the first: no other law to prove\nthe first from the second: it has no g\n" + BESIDES % "P.g")
    new.write_text("Spec P { data B { L; H; } fn f(b: B, c: B): B; law l(b: B): f(b, b) == b; }")
    rejects(["compare", old, "--", new], "do not both have f with this type")
    # An input that breaks a law may be a proof about a large value. It is no deeper than the value.
    kept = "Spec P { data B { L; H; } data V { V(B, B); } data M { M(V, V); } data T; fn u: T; fn see(t: T): M; data Is(t: T, m: M); law is(t: T, m: M): Is(t, m);%s }"
    old.write_text(kept % " law sees(t: T, m: M, h: Is(t, m)): see(t) == m;")
    new.write_text(kept % "")
    out = subprocess.run([BIN, "compare", old, "--", new], capture_output=True, text=True, timeout=60).stdout
    assert out.startswith("stronger") and "P.sees is false" in out, out
    # The laws of an exchange speak of variables, whatever names these had.
    old.write_text("Spec P { data B { L; H; } data T; fn f(B): B; fn k(T, _: B): T; fn m(s: T, s_new: T): B; fn u: T; }")
    impl.write_text("Impl I : P { data T { C(B); } fn f(b) { b } fn k(t, b) { C(b) } fn m(s, t) { L } fn u { C(L) } }")
    path.write_text("Impl M : Exchange { use I; use I@2; data SameT(a: T, b: T@2) { Is(b: B): SameT(I.C(b), I@2.C(b)); } fn moveT(s) { match s { I.C(b) => I@2.C(b); } } } "
                    "Proof R : Exchange(M) { use I; use I@2; law movedT(s) { match s { I.C(b) => Is(b); } } law f_same(x) { refl } law k_same(s, t, h, b) { Is(b) } "
                    "law m_same(s, t, h, u, v, i) { refl } law u_same { Is(L) } }")
    accepts(["exchange", old, impl, "--", old, impl, "--", path], says=EXCHANGEABLE)
    # `refl` in a pattern belongs to no version, also where the type of the equation has two.
    own = ("data W(t: T) { W(index t: T): W(t); } fn cast(index a: T, index b: T, e: a == b, w: W(a)): W(b) { match e { refl => w; } } ")
    laws = ("law same(index a: T, index b: T, e: C(a) == C(b)): a == b { match e { refl => refl; } } law no(index a: T, e: A == C(a)): L == H { match e { } }")
    for p, x in ((old, ""), (new, " D;")):
        p.write_text("Spec P { data B { L; H; } data T { A; C(T);%s } %s fn f(b: B): B; law l(b: B): f(b) == b; } "
                     "Impl I : P { fn f(b) { b } } Proof R : P(I) { law l(b) { refl } %s }" % (x, own, laws))
    accepts(["compare", old, "--", new], says=EQUIVALENT.removesuffix(EQUIVALENT.split("\n")[-1]) + BESIDES % "P.T")
    old.write_text("Spec P { data B { L; H; } fn f(b: B): B; law l(b: B): f(b) == b; }")
    impl2 = path.with_name("Impl2.yuta")
    for p, x in ((impl, ""), (impl2, " D;")):
        p.write_text("Impl I : P { data T { A; C(T);%s } %s fn f(b) { b } } Proof R : P(I) { law l(b) { refl } }" % (x, own))
    path.write_text("Proof M : Exchange { law f_same(b) { refl } }")
    accepts(["exchange", old, impl, "--", old, impl2, "--", path], says=EXCHANGEABLE)
    # The order in which modules are read is no part of what a name means.
    for p, x in ((old, "use A; use C;"), (new, "use C; use A;")):
        p.write_text("Spec A { data X { K; L; } } Spec C { data Y { K; } } Spec P { %s fn f(X): X; law l: f(K) == K; law m(y: Y): y == K; }" % x)
    accepts(["compare", old, "--", new], says=EQUIVALENT)
    # A constructor that stands for one type here and for another there. No type is expected, so its neighbour decides.
    for l, r in (("A.K == K", "K == C.K"), ("g(A.K, K) == K", "g(K, C.K) == K")):
        for p, x in ((old, l), (new, r)):
            p.write_text("Spec A { data U { K; } } Spec C { data V { K; } } Spec P { use A; use C; fn g[X](x: X, y: X): X { x } law r: %s; }" % x)
        out = subprocess.run([BIN, "compare", old, "--", new], capture_output=True, text=True, timeout=60).stdout
        assert "no other law to prove" not in out, out
    # Parameters without a name can be filled.
    old.write_text("Spec P { data N { Z; S(N); } fn f(N, _: N): N; law l(n: N, m: N): f(n, m) == m; law k(_: N): f(Z, Z) == Z; }")
    accepts(["fill", old])
    for p, x in ((old, "A = 0; B = 1;"), (new, "A = 1; B = 0;")):
        p.write_text("Spec A { data N { %s } fn f(n: N): N { 0 } law l(n: N): f(n) == A; }" % x)
    out = subprocess.run([BIN, "compare", old, "--", new], capture_output=True, text=True, timeout=60).stdout
    assert out and not out.startswith("equivalent"), out
    for p, x in ((old, "Z"), (new, "S(Z)")):
        p.write_text("Spec B { data N { Z; S(N); } } "
                     "Spec A { use B; fn out(x: N): N; } Impl I : A { use B; fn f[T]: N { %s } fn h(f: N): N { f[N] } fn out(x) { h(x) } }" % x)
    path.write_text("Proof P : Exchange { law out_same(x) { refl } }")
    p = subprocess.run([BIN, "exchange", old, "--", new, "--", path], capture_output=True, text=True, timeout=60)
    assert p.returncode and "the two sides differ" in p.stdout + p.stderr, (p.stdout, p.stderr)

# A function that is a resource has `type` in front, always with an arrow.
with tempfile.TemporaryDirectory() as d:
    path = pathlib.Path(d) / "Once.yuta"
    L = "Spec L { data B { 0; S(B); } type U { K; } type P { Q(type B -> B); } %s } Spec M { }"
    for body in ("fn f(u: U): type (B, B) -> U { fn(a, b) { u } }", "fn f(u: U): type B -> type B -> U { fn(a) { fn(b) { u } } }",
                 "fn f(once g: type B -> B): B { g(0) }", "fn f(p: (B, type B -> B)): B { let (a, g) = p; g(a) } type T { C; }",
                 "} Proof ByL : L { law l(x: B, e: type x == x -> B): x == x { refl }"):
        path.write_text(L % body)
        accepts([path], says="checked")
    for body, reason in (("fn f(g: B -o B): B { g(0) }", "unexpected character '-'"),
                         ("fn f(x: type B): B { x }", "expected '->' before ')'"), ("fn f(x: type (B -> B)): B { x }", "expected '->' before ')'"),
                         ("law l: B == type B -> B;", "expected a name before 'type'"), ("fn f: (B) -> B == B == B { 0 }", "expected '{' before '=='"),
                         ("fn f(u: U): type B -> B -> U { fn(a) { fn(b) { u } } }", "does not use every value as declared"),
                         ("fn f(reuse g: type B -> B): B { g(0) }", "sharing requires evidence"),
                         ("data D { C(type B -> B); }", "declare it with 'type'")):
        path.write_text(L % body)
        rejects([path], reason)

# An empty list, a comma at the end, and a name or a usage in a value say nothing.
with tempfile.TemporaryDirectory() as d:
    path = pathlib.Path(d) / "Empty.yuta"
    L = "Spec L { data B { 0; S(B); } fn id[T](x: T): T { x } %s }"
    for body in ("fn f(): B { 0 }", "fn f[]: B { 0 }", "fn f(x: B,): B { x }", "fn f: B { 0() }", "fn f: B { id[](0) }", "fn f: B { id[B,](0) }",
                 "fn f: B { id(0,) }", "data D[] { E; }", "data D { E(); }", "data D() { E; }", "fn f(x: B): B { match x { 0() => 0; S(k) => k; } }",
                 "fn f(x: B): B { match x { 0 => 0; S(k,) => k; } }", "fn f: () { 0 }", "fn f: B { let g: () -> B = 0; g }", "fn f: B -> B { fn() { 0 } }"):
        path.write_text(L % body)
        rejects([path], "nothing stands before")
    for body in ("fn f: (B, B) { (x: 0, 0) }", "fn f: (x: B, B) { (x: 0, 0) }", "fn f: (B, B) { (once 0, 0) }", "fn f: (B, B, B) { (0, erase x: 0, 0) }",
                 "fn f: B { let p = (x: 0, 0); 0 }"):
        path.write_text(L % body)
        rejects([path], "a part of a value has no name and no usage")
    path.write_text(L % "fn f: (x: B, y: B, x == y) { (0, 0, refl) } fn g(h: (x: B, B) -> B): B { h(0, 0) }")
    accepts([path], says="checked")

# The first word selects what is done. No flag stands in its place.
with tempfile.TemporaryDirectory() as d:
    path = pathlib.Path(d) / "run"
    path.write_text("Spec L { data B { L; H; } fn f(b: B): B { b } }")
    for words, code, says in (
            (["./run"], 0, "checked"), (["run", "run", "--", "f", "H"], 0, "H"), (["run", "run"], 2, "usage: yuta"), ([], 2, "usage: yuta"),
            (["run", "run", "--", "f", "--run"], 1, "input:1:1: unexpected character '-'"), (["build"], 2, "usage: yuta"), (["build", "run"], 2, "usage: yuta"),
            (["--help"], 2, "usage: yuta"), (["./missing"], 1, "./missing: no such file"), (["./run", "--", "f", "H"], 2, "usage: yuta"),
            (["fill", "run", "--", "x"], 2, "usage: yuta"), (["compare", "run"], 2, "usage: yuta"),
            (["--compare", "run", "--", "run"], 2, "usage: yuta")):
        p = subprocess.run([BIN, *words], cwd=d, capture_output=True, text=True, timeout=60)
        out = p.stdout + p.stderr
        assert p.returncode == code and out.startswith(says), (words, p.returncode, out)

# Unfinished programs. A hole shows what it may use and what it must give.
DRAFT = """Spec Start { } Proof Draft : Start {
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
draft({"  law suc": "  fn keep[T](x: T): T { ?kept }\n  law suc"}, "?kept", "x: T", "x: use it exactly once here")
draft({"?b": "?step"}, "written twice")
draft({**one, **some, **cells}, "checked", code=0)
draft({**one, **some, **cells, "Suc(a) { refl }": "Suc(a) { ?last }"}, "unfinished", "⊢ Suc(a) == Suc(a)")

# Moving a value along an equation, and naming the equation of a match, inside a function.
moves = """  data Row(n: Nat) { End: Row(Zero); More(index n: Nat, Row(n)): Row(Suc(n)); }
  fn same(n: Nat, r: Row(add(n, Zero))): Row(n) { rewrite <- zero(n); r }
  fn back(n: Nat, r: Row(n)): Row(n) { match add(n, Zero) as e { Zero => r; Suc(k) => %s; } }
"""
draft({**one, **some, **cells, "  law zero": "  fn zero", "  law some": moves % "same(n, { rewrite zero(n); r })" + "  law some"}, "checked", code=0)
draft({**one, **some, **cells, "  law zero": "  fn zero", "  law some": moves % "k" + "  law some"}, "type mismatch")

# A type without constructors closes any goal, and no other type does.
empty = """Spec E { data Never { } data Bit { Off; On; }
  fn flip(x: Bit): Bit { match x { Off => On; On => Off; } }
  law go(x: Bit): (x == Off -> Never) -> flip(x) == Off; }
Proof ByFlip : E { law go(x) { fn(n) { match x { Off => %s; On => refl; } } } }
"""
draft({DRAFT: empty % "match n(refl) { }"}, "checked", code=0)
draft({DRAFT: empty % "match x { }"}, "this match has no cases")

# A type is compared binder by binder, so a match inside it can depend on each.
draft({**one, **some, **cells, "  law suc": "  fn at_zero(f: Nat -> Nat): Nat { f(Zero) }\n"
       "  fn odd(a: Nat, h: (n: Nat) -> at_zero(fn(x) { match x { Zero => n; Suc(k) => k; } }) == n): Nat { a }\n  law suc"},
      "checked", code=0)

# A Spec hole takes the same form. An Impl without its Proof is unfinished.
bounded = [HERE / "Bounded" / f"{n}.yuta" for n in ("Spec", "Rotation")]
rejects(bounded, "nothing fills Bounded.reads")
rejects(bounded, "⊢ Holds(S(pred(c)), init(c), None)")
rejects(bounded, "nothing fills Bounded.starts", "init", "One")

# Types that refer to each other: laws proved together, and recursion on a resource.
indexed = HERE / "Indexed.yuta"
accepts([indexed], says="checked")
accepts([indexed], "pairs", says="More(_, (0, On), More(_, (1, Off), None))")
# What is gone when a program runs is not shown: two proofs give one answer.
GONE = """Spec S { data B { A; Z; } data Box { Pack(index p: (x: B) -> x == x, erase b: B, B); } law same(x: B): x == x; fn see: Box { Pack(same, A, Z) }
  fn both: (index b: B, B) { (A, Z) } }
Proof P : S { law same(x) { %s } }"""
with tempfile.TemporaryDirectory() as d:
    path = pathlib.Path(d) / "Gone.yuta"
    for proof in ("refl", "match x { A => refl; Z => refl; }"):
        path.write_text(GONE % proof)
        accepts([path], "see", says="Pack(_, _, Z)")
        accepts([path], "both", says="(_, Z)")
pairs = HERE / "Pairs.yuta"
accepts([pairs], says="checked")
accepts([pairs], "flip", "Push(Unit, Push(Two(Unit, Unit), None))", "None",
        says="Push(Two(Unit, Unit), Push(Unit, None))")
mutant(pairs, "S(right(b))", "right(b)", "the two sides differ")
mutant(pairs, "law apart(a: Value, b: Value, e: Two(a, b) == Unit)", "law apart(a: Value, b: Value, e: Two(a, b) == a)",
       "no case for refl")

# The lexer: its three laws, and lexers that lose a character, or cut in the wrong place.
lexer = [HERE / "Lexer" / f"{n}.yuta" for n in ("Spec", "Direct", "Proof")]
accepts(lexer, says="checked")
for old, new, reason in (("Cut(Put(c, w), ps)", "Cut(w, ps)", "the two sides differ"),
                         ("from(r, start(c))", "from(r, Full)", "this rewrite leaves the goal as it is"),
                         ("from(r, n)", "from(r, m)", "this rewrite leaves the goal as it is")):
    mutant(lexer[1], old, new, reason, before=lexer[:1], after=lexer[2:])

# Two parsers for one Spec. Their proofs hold for every grammar that one token
# decides, here with a small one and with the grammar of yuta.
def parser(*names):
    return [HERE / "Parser" / f"{n}.yuta" for n in names]


GENERAL = parser("Grammar", "Action", "Sets", "Lookahead", "Spec")
SMALL, YUTA = parser("Brackets"), parser("Yuta", "YutaSets", "Syntax", "YutaAction")
for way in ("Descent", "Machine"):
    accepts([*GENERAL, *SMALL, *parser(way, f"{way}Proof")], says="checked")
    # The generated LL(1) table checks every name/token pair.
    accepts([*GENERAL, *YUTA, *parser(way, f"{way}Proof")], says="checked", timeout=600)
for way, old, new, reason in (("Descent", "word(k, read(m, q, r))", "word(k, read(m, q, ts))", "no case for refl"),
                              ("Descent", "part(build(x, i, vs), read(m, q, r))", "read(m, q, r)", "the two sides differ"),
                              ("Machine", "put(vs, k), st, r)", "vs, st, r)", "type mismatch")):
    mutant(parser(way)[0], old, new, reason, before=[*GENERAL, *SMALL], after=parser(f"{way}Proof"))
# Two ways that begin alike, and a table that is wrong at one place.
mutant(SMALL[0], "Eat(Left)", "Eat(Right)", "the two sides differ", before=GENERAL, after=parser("Descent", "DescentProof"))
mutant(SMALL[0], "fn empty(x) { Yes }", "fn empty(x) { No }", "the two sides differ", before=GENERAL, after=parser("Descent", "DescentProof"))

# An Impl may use what fills another Spec, and then knows it. Nobody else does.
with tempfile.TemporaryDirectory() as d:
    path = pathlib.Path(d) / "Known.yuta"
    known = """Spec S { data A; fn a: A; }
Spec R { use S; fn other(x: A): A; law moves: other(a) == a; }
Impl X : S { data A { P; Q; } fn a { P } }
Impl Y : R { use X; fn other(x) { match x { P => P; Q => P; } } }
Proof Z : R(Y) { use X; law moves { refl } }
"""
    path.write_text(known)
    accepts([path], says="checked")
    path.write_text(known.replace("Impl Y : R { use X;", "Impl Y : R {"))
    rejects([path], "the contents of A are not public here")
    path.write_text(known.replace("use X;", ""))
    rejects([path], "the contents of A are not public here")
    path.write_text(known.replace("Impl X : S {", "Impl X : S { use Y;"))
    rejects([path], "X and Y use each other")
    # No module relies on itself here, but what fills the two Specs does.
    path.write_text("Spec S { data N { Z; O; } fn f: N; } Spec T { use S; fn g: N; } Impl I : S { use T; fn f { g } } Impl J : T { use S; fn g { f } }")
    rejects([path], "Specs are filled in a circle")

# A type whose indices use what its Spec leaves open.
REACH = HERE / "Reach.yuta"
accepts([REACH], says="checked")
mutant(REACH, "fn one: Reach(step(start))", "fn one: Reach(start)", "type mismatch")

print("one language: passed")
