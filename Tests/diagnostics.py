"""What a refused program is told: every fault with its place, what waits for it,
and a counterexample of a false equation."""
import pathlib
import re
import subprocess
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parents[1]
YUTA = ROOT / ".lake/build/bin/yuta"
BASE = """Spec M {
  data N { Z; S(N); }
  data B { Y; T; }
  type R { R(N); }
  fn add(a: N, b: N): N { match a { Z => b; S(m) => S(add(m, b)); } }
"""


with tempfile.TemporaryDirectory() as directory:
    missing = pathlib.Path(directory) / "missing.yuta"
    result = subprocess.run([YUTA, missing], capture_output=True, text=True, timeout=10)
    assert result.returncode == 1 and result.stderr.startswith(f"{missing}:"), result.stderr


def told(body, places, count, *says):
    """`places` are the line and the text at which each fault starts."""
    with tempfile.TemporaryDirectory() as d:
        source = BASE + body + "}\n"
        file = pathlib.Path(d) / "M.yuta"
        file.write_text(source)
        r = subprocess.run([YUTA, file], capture_output=True, text=True, timeout=100)
        out = r.stdout + r.stderr
        lines = source.split("\n")
        found = [(int(a), int(b)) for a, b in re.findall(r"^\S*M\.yuta:(\d+):(\d+)", out, re.M)]
        want = [(n, lines[n - 1].rindex(x) + 1) for n, x in places]
        assert r.returncode == 1 and found == want, (body, want, out)
        assert f"{count[0]} wrong, {count[1]} waiting" in out, out
        for x in says:
            assert x in out, (x, out)


# Two declarations, and two branches of one.
told("  fn f(a: N): N { Y }\n  fn g(a: N): B { Z }\n", [(6, "Y"), (7, "Z")], (2, 0))
told("  fn f(a: N): N { match a { Z => Y;\n    S(m) => T; } }\n", [(6, "Y"), (7, "T")], (2, 0))
# A step that needs the refused one is not another fault.
told("  fn f(a: N): N { Y }\n  law l(a: N): f(a) == Z { refl }\n", [(6, "Y")], (1, 1))
# Two faults around a recursion on a second argument, whose calls are none.
told("  fn ack(a: N, b: N): N { match a { Z => Y;\n    S(m) => match b { Z => T; S(n) => ack(m, ack(S(m), n)); }; } }\n",
     [(6, "Y"), (7, "T")], (2, 0))
# The kernel refuses a whole declaration; the place is found by leaving parts out.
told("  fn f(r: R, s: R): R { match r { R(a) =>\n    r; } }\n", [(7, "r;")], (1, 0),
     "f does not use every value as declared", "s: use it exactly once here")
# A single occurrence may sit in a place whose demand is many.
SAVE = "  fn save(s: R): N { match s { R(x) => x; } }\n"
LOAD = "  fn load(r: N): R { match r { Z => R(Z); S(n) => R(S(n)); } }\n"
MATCH = " Use 'match' on the value first."
BOTH = " Use 'match' on the value first or declare r 'once'."
for decl, body, start, source, place, hint in [
    (LOAD, "go(s: R): R { load(save(s)) }", "(save", "s", "parameter r", BOTH),
    (LOAD, "via(s: R): R { let r = save(s); load(r) }", "let", "s", "'let' binding r", MATCH),
    ("", "local(s: R): N { let r = save(s); r }", "let", "s", "'let' binding r", BOTH),
    ("  fn ignore(_: N): N { Z }\n", "anon(state: R): N { ignore(save(state)) }", "(save", "state", "an argument", MATCH),
    ("", "box(s: R): R { R(save(s)) }", "(save", "s", "a field", MATCH),
    ("  data D { D(item: N); }\n", "named(s: R): D { D(save(s)) }", "(save", "s", "field item", MATCH),
    ("", "pair(s: R): (N, N) { (save(s), Z) }", "(save", "s", "a field", MATCH),
    ("", "apply(s: R, f: N -> N): N { f(save(s)) }", "(save", "s", "an argument", MATCH),
    ("", "apply(s: R, f: (v: N) -> N): N { f(save(s)) }", "(save", "s", "parameter v", MATCH),
    ("  fn applyTo(f: N -> N): N { f(Z) }\n", "applyOnce(once g: N -> N): N { applyTo(g) }", "(g)", "g", "parameter f", " Declare f 'once'."),
    ("  fn twice(x: N): (N, N) { (x, x) }\n", "dup(s: R): (N, N) { twice(save(s)) }", "(save", "s", "parameter x", MATCH),
    ("  fn twice(f: N -> N): N { f(f(Z)) }\n", "closed(once g: N -> N): N { twice(g) }", "(g)", "g", "parameter f", ""),
]:
    told(SAVE + decl + "  fn " + body + "\n", [(7 + decl.count("\n"), start)], (1, 0),
         f"a value computed from {source} goes to {place}, which may be used many times.{hint}\n")
# A missing use or two written uses still get the old message.
for expr, start in [("Z", "Z"), ("add(save(s), save(s))", "(save(s),")]:
    told(SAVE + "  fn f(s: R): N { " + expr + " }\n", [(7, start)], (1, 0), "s: use it exactly once here")
# A wrong type inside the term is no wrong use of a value, and its place is found too.
told("""  data D(n: N, m: N) { D(n: N, m: N): D(n, m); }
  law d(n: N): D(n, add(n, n)) { D(n, add(n, n)) }
  law l(n: N): n == n { match d(n) as z { D(_, _) => refl; } }
""", [(8, "match d")], (1, 0), "type mismatch: a part of this")
# A hole uses nothing, so what the kernel does not take is a type in front of it.
# (That it does not take this one is a limit of `match w as e`, and no fault of the program.)
told("""  data U { U(N, N); }
  data F(n: N, l: N) { F(n: N): F(n, Z); }
  data Q(u: U) { Q(a: N, l: N, F(add(a, a), l)): Q(U(add(a, a), l)); }
  law l(u: U, h: Q(u)): Q(u) { match h { Q(a, l, w) => match w as e { F(_) => ?h; }; } }
""", [(9, "?h")], (1, 0), "the type of e does not hold together here: type mismatch")
# Two types with one short name are written with their modules, wherever they are read together.
TWICE = "}\nSpec A { data T { O; } }\nSpec B { data T { I; } }\nSpec C { use A; use B;\n  data L[X] { L(X); }\n"
told(TWICE + "  fn g(x: A.T): B.T { x }\n", [(11, "x")], (1, 0), "found    A.T\n  expected B.T\n    x: A.T\n  ⊢ B.T")
told(TWICE + "  fn g(x: L[A.T]): L[B.T] { x }\n", [(11, "x")], (1, 0), "found    L[A.T]\n  expected L[B.T]")
told(TWICE + "  fn g: A.T -> A.T { fn(x: B.T) { x } }\n", [(11, "x: B")], (1, 0), "parameter x has type B.T, but A.T was expected")
told(TWICE + "  fn g(x: A.T): L[A.T] { x }\n", [(11, "x")], (1, 0), "found    T\n  expected L[T]")
# An equation is false, or only its proof is wrong.
told("  law l(a: N): add(a, Z) == S(a) { match a { Z =>\n    refl; S(m) => refl; } }\n", [(7, "refl; S"), (7, "refl; }")], (2, 0),
     "the law l is false at a = Z")
# The search for a counterexample has a limit: this one has too many small inputs.
start = time.time()
told("""  data Re { Never; Empty; One(B); Or(Re, Re); Then(Re, Re); Many(Re); }
  data Text { End; Put(B, Text); }
  fn append(a: Text, b: Text): Text { match a { End => b; Put(x, r) => Put(x, append(r, b)); } }
  data Match(r: Re, t: Text) {
    MEmpty: Match(Empty, End);
    MOne(x: B): Match(One(x), Put(x, End));
    MLeft(p: Re, q: Re, t: Text, Match(p, t)): Match(Or(p, q), t);
    MRight(p: Re, q: Re, t: Text, Match(q, t)): Match(Or(p, q), t);
    MThen(p: Re, q: Re, t: Text, a: Text, b: Text, t == append(a, b), Match(p, a), Match(q, b)): Match(Then(p, q), t);
  }
  fn size(r: Re): N { match r { Or(p, q) => add(size(p), size(q)); _ => Z; } }
  law l(p: Re, q: Re, t: Text, a: Text, b: Text, m: Match(p, a), n: Match(q, b), e: t == append(a, b)): size(p) == size(q) {
    refl }
""", [(18, "refl")], (1, 0))
assert time.time() - start < 10, "the search for a counterexample takes too long"
# A fault is told when it is found. The long proof after this one is read on, and is not waited for.
with tempfile.TemporaryDirectory() as d:
    given = [ROOT / f"Examples/Codegen/{x}.yuta" for x in ("Spec", "Direct", "Proof")]
    text = given[1].read_text()
    assert "On => Slot(whole)" in text
    changed = pathlib.Path(d) / "Direct.yuta"
    changed.write_text(text.replace("On => Slot(whole)", "On => Slot(0)"))
    p = subprocess.Popen([YUTA, given[0], changed, given[2]], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    try:
        first = p.stderr.readline()
        assert re.search(r"Proof\.yuta:\d+:\d+: type mismatch", first), first
        assert p.poll() is None, "the first fault came only at the end"
    finally:
        p.kill()
        p.communicate()
# A failure that chooses between readings must be asked for with `trial`, or the
# reading goes on with a hole in it and the wrong one is chosen.
own = [x for x in (ROOT / "Yuta/Surface_Terms.lean").read_text().split("\n") if re.search(r"\bcatch [a-z_]+ =>", x)]
assert len(own) == 4, ("use `trial` instead of `try ... catch`", own)
print("diagnostics: passed")
