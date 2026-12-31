"""Observe source results at word, closure and ownership boundaries.

The cases come from the former backend regressions. No compiler or Wasm
runner is needed here. Tests/WasmMemorySites.lean checks the join plan.
"""
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
YUTA = ROOT / ".lake/build/bin/yuta"
WORD = ["Examples/Word/Word.yuta"]
BYTES = WORD + ["Examples/Word/Bytes.yuta"]


def check(src, fn, args, want, imports=()):
    got = subprocess.run([YUTA, "run", *imports, src, "--", fn, *map(str, args)],
                         cwd=ROOT, check=True, capture_output=True, text=True, timeout=60)
    assert got.stdout.strip() == want, (fn, args, want, got.stdout)


with tempfile.TemporaryDirectory() as directory:
    d = Path(directory)
    src = d / "Case.yuta"
    # A pair encoded with radix 2**64 must not turn division into a shift by zero.
    src.write_text("""Spec Wide { use Word;
      data One { Z; }
      fn zero(v: U64): (U64,U64) { (sub(v,v),v) }
      fn half(v: U64,w: U64): (U64,U64) { (sub(v,w),v) }
      fn three(v: U64): (U64,U64) { (3,v) }
      fn swap(v: U64,w: U64): (U64,U64) { (w,v) }
      fn one(v: U64): (One,U64) { (Z,v) }
      fn deep(v: U64): ((One,U64),U64) { ((Z,sub(v,v)),v) }
      fn all(x: U64): (U64,(U64,(U64,(U64,(U64,(U64,U64)))))) {
        let (a,b) = zero(x); let (c,e) = half(x,x); let (f,g) = half(x,9);
        let (h,i) = three(x); let (j,k) = swap(x,5); let (l,m) = one(x);
        let (p,q) = deep(x); let (r,s) = p;
        (a,(add(b,e),(c,(add(f,g),(add(h,i),(add(j,k),add(add(m,q),s))))))) }
    }""")
    for x in [0, 1, 7, 300, 2**32, 2**64-1]:
        a, b, c, e = (n % 2**64 for n in (2*x, 2*x-9, x+3, x+5))
        check(src, "Wide.all", [x], f"(0, ({a}, (0, ({b}, ({c}, ({e}, {a}))))))", WORD)

    src.write_text("""Spec Sorts { use Word;
      data Up { Top; Down(Low); }
      data Low { Floor; Lift(U64,Up); }
      fn up(v: Up): U64 { match v { Top => 2; Down(w) => low(w); } }
      fn low(w: Low): U64 { match w { Floor => 1; Lift(p,v) => sub(p,up(v)); } }
      fn floor(x: U64): Low { Floor }
      fn lift(x: U64): Low { Lift(x,Top) }
      fn all(x: U64): (U64,(U64,U64)) {
        (up(Down(Lift(x,Down(Lift(9,Top))))),
          (match floor(x) { Floor => 1; Lift(v,r) => sub(2,v); },
            match lift(x) { Floor => 1; Lift(v,r) => sub(v,2); })) }
    }""")
    for x in [0, 7, 2**64-1]:
        check(src, "Sorts.all", [x], f"({(x-7) % 2**64}, (1, {(x-2) % 2**64}))", WORD)

    src.write_text("""Spec Sorts { use Word;
      data Flag { F; G; }
      data A { Z; S(B); }
      data B { T(A); Wide(U64,A); }
      fn tag(a: A): Flag { match a { Z => F; _ => G; } }
      fn joined(x: Flag): Flag { tag(match x { F => Z; G => S(T(Z)); }) }
      fn number(a: A): U64 { match a { Z => 0; _ => 1; } }
      fn separate(x: Flag): U64 { number(S(T(Z))) }
      fn make(x: Flag): A { S(Wide(7,Z)) }
      fn returned(x: Flag): Flag { match make(x) { Z => F; _ => G; } }
      fn relay(a: A): A { match a { Z => Z; _ => a; } }
      fn nested(x: Flag): Flag {
        match relay(match x { F => Z; G => S(T(Z)); }) { Z => F; _ => G; } }
    }""")
    for x in ["F", "G"]:
        for fn, answer in [("joined", x), ("separate", "1"), ("returned", "G"), ("nested", x)]:
            check(src, "Sorts." + fn, [x], answer, WORD)

    src.write_text("""Spec Sorts { use Word; use Bytes;
      data A { Z; Next(Low); }
      data Low { T; Back(A); }
      fn keep(index i: U64,x: U64): U64 { x }
      fn go(a: Bytes,x: U64): (U64,Bytes) {
        (keep(x,x),{ let b: Low = match a { End => T; _ => Back(Z); };
          match b { T => End; Back(_) => More(1,End); } }) }
    }""")
    # An erased argument must not force the impossible branch.
    for x, answer in [("End", "End"), ("More(5,End)", "More(1, End)")]:
        check(src, "Sorts.go", [x, 254], f"(254, {answer})", BYTES)

    src.write_text("""Spec Capture { use Word; use Bytes;
      fn f(a: Bytes): Byte {
        let h: Byte -> Byte = match a {
          End => flipByte;
          More(c,s) => fn(u) { let b: U64 = size(a); u };
        };
        h(0) }
    }""")
    for x, answer in [("End", "255"), ("More(7,End)", "0"), ("More(1,More(2,End))", "0")]:
        check(src, "Capture.f", [x], answer, BYTES)

    # The join can produce a fresh pair or alias the still-observable input.
    head = """
      data Nat { 0; S(Nat) = 1; }
      data D { A; P(Nat, Nat); }
      type Box { Nil; Full(Nat); }
      fn work(n: Nat, m: Nat, d: D): Box { match n { 0 => """
    pick = "S(k) => let x: D = match m { 0 => P(k, k); S(j) => d; }; match x { A => "
    tail = """
      fn both(n: Nat, m: Nat, d: D): (Box, D) { (work(n, m, d), d) }
      fn main(n: Nat, m: Nat): (Box, D) { both(n, m, P(m, n)) } }"""
    works = {"Join": "Nil; " + pick + "work(k, m, d); P(_, _) => Full(k); }; } }",
             "Two": "Full(m); " + pick + """Nil; P(_, _) => match work(k, m, d) {
               Nil => Nil; Full(y) => Full(S(y)); }; }; } }"""}
    for name, body in works.items():
        src = d / f"{name}.yuta"
        src.write_text(f"Spec {name} {{" + head + body + tail)
        for n in range(4):
            for m in range(3):
                box = ("Nil" if n == 0 else f"Full({n-1})") if name == "Join" else f"Full({n+m})"
                check(src, f"{name}.main", [n, m], f"({box}, P({m}, {n}))")

    # Observe the nested record through a captured function at the 16-field boundary.
    rows = "".join(f"data T{n} {{ C{n}({','.join(['B']*n)}); }} " for n in [15,16])
    src.write_text("Spec A { data B { X; Y; } " + rows + """
      data T17 { C17(T16,B); }
      data Box { Wrap(T17,T15); }
      data L { End; Next(L); }
      data F { Id; Apply(T17 -> T17); }
      fn loop(l:L,x:T17):T17 { match l {
        End => x; Next(r) => loop(r,x); } }
      fn go(l:L,b:B,p:Box):Box { match p { Wrap(x,t) =>
        let f:F = match b { X => Id; Y => Apply(fn(z){ loop(l,z) }); };
        let y:T17 = match f { Id => x; Apply(g) => g(x); };
        match y { C17(a,c) => Wrap(C17(a,b),t); }; } }
    }""")
    def row(n):
        return f"C{n}(" + ", ".join(("X","Y")[i%2] for i in range(n)) + ")"
    def box(b):
        return f"Wrap(C17({row(16)}, {b}), {row(15)})"
    for b in ["X", "Y"]:
        args = ["Next(Next(End))", b, box("X")]
        check(src, "A.go", args, box(b))
