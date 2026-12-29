"""Every part owes all of its declarations, regardless of imports or file order."""
from pathlib import Path
import subprocess
import tempfile

YUTA = Path(__file__).resolve().parents[1] / ".lake/build/bin/yuta"
SPEC = "Spec Q { data B { L; H; } data T; fn f: B; fn g: B; law a: f == L; law b: f == L; }"
IMPL = "Impl I : Q { data T { X; } fn f { L } fn g { H } }"
PROOF = "Proof P : Q(I) { law a { refl } law b { a } }"


def check(files, *errors):
    result = subprocess.run([YUTA, *files], text=True, capture_output=True, timeout=30)
    out = result.stdout + result.stderr
    assert result.returncode == int(bool(errors)), out
    if not errors:
        assert result.stdout == "checked\n", out
    for error in errors:
        assert error in out, (error, out)


with tempfile.TemporaryDirectory() as tmp:
    def part(name, text):
        path = Path(tmp, name + ".yuta")
        path.write_text(text)
        return path

    q = part("Spec", SPEC)
    i = part("Impl", IMPL)
    p = part("Proof", PROOF)
    check([q, i, p])
    for use in ("", "use I; "):
        j = part("J", "Impl J : Q { " + use + "fn g { H } }")
        a = part("I", "Impl I : Q { data T { X; } fn f { L } }")
        for files in [[q, a, j, p], [p, j, a, q]]:
            check(files, "unfinished", "I.yuta:1:", "I: nothing fills Q.g", "J.yuta:1:",
                  "J: nothing fills Q.T", "J: nothing fills Q.f", "Spec.yuta:1:")
    for use in ("", "use P; "):
        b = part("R", "Proof R : Q(I) { " + use + "law b { a } }")
        a = part("P", "Proof P : Q(I) { law a { refl } }")
        for files in [[q, i, a, b], [b, a, i, q]]:
            check(files, "P.yuta:1:", "P: nothing fills Q.b", "R.yuta:1:", "R: nothing fills Q.a")
    check([q, i, part("Bad", PROOF.replace("law a", "fn f { L } law a"))], "only an Impl")
    check([q, i, part("Bare", PROOF.replace("Q(I)", "Q"))], "Proof P : Q(I)")
    check([q, i, p, p], "module P appears twice")
print("Each Impl and each Proof fills its own holes.")


def program(source, *args, error=None, says="checked"):
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder, "Parts.yuta")
        path.write_text(source)
        cmd = ["run", path, "--", *args] if args else [path]
        p = subprocess.run([YUTA, *cmd], text=True, capture_output=True, timeout=30)
        out = p.stdout + p.stderr
        assert p.returncode == int(error is not None), (source, args, out)
        assert (error in out if error else p.stdout.strip() == says), (source, args, out)


# 外部の仮定は一つの位置を共有する。担当する仕様には穴を残せない。
EXTERNAL = """Spec Queue { data Bit { On; Off; } data State; fn start: State; fn read(s: State): Bit; }
Spec Client { use Queue; fn test: Bit; fn local: Bit; law good: local == On; }
Impl I : Client { use Queue; fn test { read(start) } fn local { On } }
Proof P : Client(I) { use Queue; law good { refl } }"""
program(EXTERNAL, says="checked, open: Queue.State, Queue.start, Queue.read")
program(EXTERNAL, "Client.local", says="On")
program(EXTERNAL, "Client.test", error="does not exist at run time")
program(EXTERNAL.split("Proof")[0], error="nothing fills Client.good")
program(EXTERNAL.replace("fn local { On }", ""), error="nothing fills Client.local")
program(EXTERNAL.replace("law good { refl }", "law good { start }"), error="type mismatch")
program(EXTERNAL + """
Impl Ring : Queue { data State { S; } fn start { S } fn read(s) { Off } }
""", "Client.test", says="Off")
program(EXTERNAL + """
Spec More { use Queue; fn f: Bit; }
Impl J : More { use Queue; fn f { read(start) } }
""", says="checked, open: Queue.State, Queue.start, Queue.read")
program("""Spec X { data B { T; F; } fn id[A](a: A): A; law ok: id(T) == T; }
Spec Y { use X; law okY: id(T) == T; }
Proof P : Y { use X; law okY { ok } }""", says="checked, open: X.id, X.ok")
program("""Spec X { data Box[T]; fn wrap[T](x: T): Box[T]; }
Spec Q { use X; data K; fn make(k: K): Box[K]; }
Impl I : Q { use X; data K { A; } fn make(k) { wrap(k) } }""",
        says="checked, open: X.Box, X.wrap")

# 実装自身、担当する仕様、外部の宣言の順。変数と修飾名はそのまま読む。
PRIORITY = """Spec Word { data B { T; F; } fn less: B { F } }
Spec Limits { use Word; fn less: B { T } fn f: B; law a: f == T; }
Impl I : Limits { use Word; fn f { less } fn other: B { Word.less } fn local(less: B): B { less } }
Proof P : Limits(I) { use Word; law a { refl } law same: less == T { refl } }"""
program(PRIORITY, "Limits.f", says="T")
program(PRIORITY, "I.other", says="F")
program(PRIORITY, "I.local", "F", says="F")
program(PRIORITY.replace("fn f { less }", "fn f { Word.less }"), error="the two sides differ")
program("""Spec A { data B { T; F; } fn x: B { T } }
Spec Bx { use A; fn x: B { F } }
Spec S { use A; fn f: B; }
Impl I : S { use A; use Bx; fn f { x } }""", error="declared in")

# head の型を正規化すると some の呼び出しは消える。再読では両方の型で必要。
GENERIC = """Spec L {
  data Bit { On; Off; }
  data List[T] { Nil; Cons(T, List[T]); }
  fn some[T](a: List[T]): Bit { match a { Nil => Off; Cons(x, r) => On; } }
  fn head[T](a: List[T], e: some(a) == On): T {
    match a { Nil => match e { }; Cons(x, r) => x; }
  }
  fn first: Bit { head(Cons(On, Nil), refl) }
  law z: first == On;
}
Proof LP : L { law z { refl } }"""
program(GENERIC, "first", says="On")
program(GENERIC.replace("fn first:", "fn other: List[Bit] { head(Cons(Cons(Off, Nil), Nil), refl) } fn first:"),
        "other", says="Cons(Off, Nil)")
program(GENERIC.replace("first == On", "first == Off"), error="the two sides differ")
program(GENERIC.replace("head(Cons(On, Nil), refl)", "head[Bit](Nil, refl)"), error="the two sides differ")

# 利用者がいなくても、仕様を開いたまま作った核の型に接続できなければならない。
BACK = """Spec Q { data N { Z; S(N); } data G; data P { C(G); L; } fn mk: P; }
Impl I : Q { data G { G(P, P); E; } fn mk: P { C(G(L, L)) } }"""
program(BACK, error="refers back to P")
program(BACK.replace("G(P, P)", "G(N, N)").replace("G(L, L)", "G(Z, Z)"))
program("""Spec Q { data N { Z; } data P(n: N); } Impl I : Q { data P { U; } }""", error="indices")

# 型引数の具体化と名前の衝突は、別々に通っても同時には通らない。
DROP = "Spec S { data B { T; F; } type R { Mk; } fn drop[X](x: X): B; }"
IGNORE = "Impl I : S { fn drop[X](x) { T } }"
USE = "Spec U { use S; fn f: B { drop[R](Mk) } }"
program(DROP + IGNORE)
program(DROP + USE, says="checked, open: S.drop")
program(DROP + IGNORE + USE, error="does not use every value")
program(DROP + IGNORE + USE.replace("Spec U", "Spec I"), error="module I appears twice")

# 法則と同じ型の証拠でも、関数から使うものは fn として検査する。
FACT = """Spec Math { data N { Z; S(N); }
  fn plus(a: N, b: N): N { match a { Z => b; S(k) => S(plus(k, b)); } }
  fn zero(a: N): plus(Z, a) == a;
  fn call(a: N): plus(Z, a) == a { zero(a) }
}
Impl I : Math { fn zero(a) { refl } }"""
program(FACT)
LAW = FACT.replace("fn zero", "law zero").replace("Impl I", "Proof I")
program(LAW, error="only laws may use it")
program(LAW.split("Proof")[0], error="only laws may use it")
program(LAW.replace("fn call(a: N): plus(Z, a) == a { zero(a) }", "law call(a: N): plus(Z, a) == a;")
        .replace("law zero(a) { refl }", "law zero(a) { refl } law call(a) { zero(a) }"))
program("Library L { }", error="write a Spec, put implementations in an Impl and proofs in a Proof")
program("Spec S { data B { T; } law ok: T == T { refl } }", error="put the proof of ok in a Proof")

# 片側の証明で残った仮定を、反対側の証明で循環させてはならない。
base = "Spec Base { data B { T; } } "
for specs, left, right, a, b in [
    ("Spec X { use Base; law x: T == T; } Spec W { use Base; law w: T == T; }",
     "Proof PX : X { use W; law x { w } }", "Proof PW : W { use X; law w { x } }", "X.x", "W.w"),
    ("Spec A { use Base; law a: T == T; } Spec Bx { use A; use Base; law b: T == T; }",
     "Proof PA : A { use Bx; law a { b } }", "Proof PB : Bx { law b { a } }", "A.a", "Bx.b"),
]:
    program(base + specs + left, says="checked, open: " + b)
    program(base + specs + right, says="checked, open: " + a)
    program(base + specs + left + right, error="Specs are filled in a circle")
program("Spec S { data B { T; } law a: T == T; law b: T == T; } Proof P : S { law a { b } law b { a } }",
        error="calls itself through others")

# 使われなかった仮定の型も、先に接続した関数を使っている。
program("""Spec X { data N { Z; } fn id(n: N): N { n } fn a: N; law b: id(Z) == Z; }
Spec S { use X; fn f: N; } Impl I : S { use X; fn f { a } }""",
        says="checked, open: X.a, X.b")
