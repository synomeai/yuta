"""Regression cases at the typed translation boundary."""
from pathlib import Path
import subprocess
import tempfile
from many import check

root = Path(__file__).resolve().parents[1]
bin_dir = root / ".lake/build/bin"
word = ["Examples/Word/Word.yuta", "Examples/Word/Bytes.yuta"]


def run(*args):
    subprocess.run(args, cwd=root, check=True, timeout=90)


def check_records(d):
    from build_scale import build, timed
    src, out = d / "Records.yuta", d / "records"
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
    _, _, _, layout = build(bin_dir/"yuta", [src], "A.go", out)
    widths = {v["makers"][0][0]: (v["words"], v["record"])
              for v in layout["types"].values() if v.get("makers")}
    assert widths["C15"] == (15, True) and widths["C16"] == (16, True)
    assert widths["C17"] == (1, False) and widths["Wrap"] == (16, True)
    def row(n):
        return f"C{n}(" + ", ".join(("X","Y")[i%2] for i in range(n)) + ")"
    def box(b):
        return f"Wrap(C17({row(16)}, {b}), {row(15)})"
    for b in ["X", "Y"]:
        args = ["Next(Next(End))", b, box("X")]
        for cmd in ([out], [bin_dir/"yuta", "run", src, "--", "A.go"]):
            assert timed([*cmd, *args])[2].strip() == box(b)


def check_wide(d):
    """Numbers of a pair together are above a word: 2^64 is no shift by 64."""
    from build_scale import build, timed
    src, out = d / "Wide.yuta", d / "wide"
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
    build(bin_dir / "yuta", ["Examples/Word/Word.yuta", src], "Wide.all", out)
    for x in [0, 1, 7, 300, 2**32, 2**64-1]:
        want = [0, 2*x, 0, 2*x-9, x+3, x+5, 2*x]
        for cmd in ([bin_dir/"yuta", "run", "Examples/Word/Word.yuta", src, "--", "Wide.all", str(x)], [out, str(x)]):
            got = [int(n) for n in timed(cmd)[2].replace("(", " ").replace(")", " ").replace(",", " ").split()]
            assert got == [n % 2**64 for n in want], (x, cmd[0], got)


def check_sorts(d):
    """Known and dynamic subjects of mutually defined types."""
    from build_scale import build, timed
    src, out = d / "Sorts.yuta", d / "sorts"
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
    build(bin_dir / "yuta", ["Examples/Word/Word.yuta", src], "Sorts.all", out)
    for x in [0, 7, 2**64-1]:
        want = f"({(x-7) % 2**64}, (1, {(x-2) % 2**64}))"
        for cmd in ([bin_dir/"yuta", "run", "Examples/Word/Word.yuta", src, "--", "Sorts.all", str(x)], [out, str(x)]):
            got = timed(cmd)[2].strip().replace("((", "(").replace("))", ")")
            assert got.replace("(", "").replace(")", "") == want.replace("(", "").replace(")", ""), (x, got)

    # A numeric input can turn the entire function into a lookup table.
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
    files = [word[0], src]
    for name, answers in [("Sorts.joined", ["F", "G"]), ("Sorts.separate", ["1", "1"]),
                          ("Sorts.returned", ["G", "G"]), ("Sorts.nested", ["F", "G"])]:
        build(bin_dir / "yuta", files, name, out)
        for x, want in zip(["F", "G"], answers):
            interpreted = timed([bin_dir / "yuta", "run", *files, "--", name, x])[2].strip()
            compiled = timed([out, x])[2].strip()
            assert interpreted == compiled == want, (name, x, interpreted, compiled)

    # An erased polynomial argument used to emit an unconditional trap.
    # Sharing with the impossible arms below kept it alive through pruning.
    src.write_text("""Spec Sorts { use Word; use Bytes;
      data A { Z; Next(Low); }
      data Low { T; Back(A); }
      fn keep(index i: U64,x: U64): U64 { x }
      fn go(a: Bytes,x: U64): (U64,Bytes) {
        (keep(x,x),{ let b: Low = match a { End => T; _ => Back(Z); };
          match b { T => End; Back(_) => More(1,End); } }) }
    }""")
    files = [*word, src]
    build(bin_dir / "yuta", files, "Sorts.go", out)
    for a in ["End", "More(5,End)"]:
        args = ["Sorts.go", a, "254"]
        interpreted = timed([bin_dir / "yuta", "run", *files, "--", *args])[2].strip()
        compiled = timed([out, a, "254"])[2].strip()
        assert interpreted == compiled, (a, interpreted, compiled)


def check_unused_capture(d):
    """The unused size call must not read fields omitted from the closure."""
    from build_scale import build, timed
    src, out = d / "Capture.yuta", d / "capture"
    src.write_text("""Spec Capture { use Word; use Bytes;
      fn f(a: Bytes): Byte {
        let h: Byte -> Byte = match a {
          End => flipByte;
          More(c,s) => fn(u) { let b: U64 = size(a); u };
        };
        h(0) }
    }""")
    build(bin_dir / "yuta", [*word, src], "Capture.f", out)
    for a, want in [("End", "255"), ("More(7,End)", "0"), ("More(1,More(2,End))", "0")]:
        interpreted = timed([bin_dir / "yuta", "run", *word, src, "--", "Capture.f", a])[2].strip()
        compiled = timed([out, a])[2].strip()
        assert interpreted == compiled == want, (a, interpreted, compiled)


def check_join(d):
    """After a join `x` is a new cell on one path and the shared `d` on the other."""
    from build_scale import build, timed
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
        src, out = d / f"{name}.yuta", d / name
        src.write_text(f"Spec {name} {{" + head + body + tail)
        build(bin_dir / "yuta", [src], f"{name}.main", out)
        for n in range(4):
            for m in range(3):
                box = ("Nil" if n == 0 else f"Full({n-1})") if name == "Join" else f"Full({n+m})"
                for cmd in ([bin_dir/"yuta", "run", src, "--", f"{name}.main"], [out]):
                    got = timed([*cmd, str(n), str(m)])[2].strip()
                    assert got == f"({box}, P({m}, {n}))", (name, n, m, cmd[0], got)


def check_inline(binary, d):
    # 1024 constructors, but only ten doublings in the source.
    from build_scale import build, source, timed
    src, out = d / "Double.yuta", d / "double"
    want = "Cons(" * 1024 + "Nil" + ")" * 1024

    def check_case(text, answer=want, args=()):
        src.write_text(text)
        _, _, wasm, _ = build(binary, [src], "A.f", out)
        assert len(wasm) < 32000, len(wasm)
        assert timed([out, *args])[2].strip() == answer

    # StateT restores the emitted code, but must not refund failed probes.
    probe = d / "Failed.lean"
    probe.write_text("""import Yuta.Surface.Compile
open Surface.Compile
def failed : M Nat := do
  modify fun s => {s with inlineLeft := some 1}
  put (.set 1 (.tag (.const 2)))
  throw "test"
def main : IO Unit := do
  let w : World := ⟨#[], {}, 0, #[], []⟩
  let (_,s) ← IO.ofExcept (((attempt failed 7).run w).run {inlineLeft := some 2})
  unless s.inlineLeft == some 0 && s.code.isEmpty do throw (IO.userError "rollback")
  IO.println "ok"
""")
    run("lake", "env", "lean", "-M3500", "--run", probe)
    check_case(source("chain", 10), args=("Nil",))
    for head, param, prefix, ty, step, end, answer in [
        ("data L { Nil; Cons(L); }", "(h:L -> L,x:L)", "h,", "L", "h(x)",
         "fn f:L { f10(fn(z){ Cons(z) },Nil) }", want),
        ("data L[T] { Nil; Cons(L[T]); } data B { X; Y; }", "[T](x:L[T])", "", "L[T]", "Cons(x)",
         "fn f:L[B] { f10[B](Nil) }", want),
        ("data N { 0; S(N)=1; } data V(n:N) { E: V(0); C(index n:N,V(n)): V(n); } "
         "fn count(index k:N,x:V(k)):N { match x { E => 0; C(j,r) => S(count(j,r)); } }",
         "(index k:N,x:V(k))", "k,", "V(k)", "C(k,x)", "fn f:N { count(0,f10(0,E)) }", "1024"),
    ]:
        text = "Spec A { " + head + f" fn f0{param}:{ty} {{ {step} }} "
        for i in range(10):
            call = f"f{i}" + ("[T]" if param.startswith("[") else "") + "(" + prefix
            text += f"fn f{i+1}{param}:{ty} {{ {call}{call}x)) }} "
        check_case(text + end + " }", answer)

    # A different closure at each edge must not create a separate body for every path.
    text = """Spec A {
      data L { Nil; Cons(L); }
      data N { 0; S(N)=1; }
      fn count(x:L):N { match x { Nil => 0; Cons(y) => S(count(y)); } }
      fn f0(h:L -> L,x:L):L { h(x) }
    """
    for i in range(9):
        text += (f"fn f{i+1}(h:L -> L,x:L):L {{ "
                 f"f{i}(fn(y){{Cons(h(y))}},f{i}(fn(z){{h(Cons(z))}},x)) }} ")
    src.write_text(text + "fn f:N { count(f9(fn(z){z},Nil)) } }")
    _, _, wasm, _ = build(binary, [src], "A.f", out)
    assert len(wasm) < 200000, len(wasm)
    assert timed([out])[2].strip() == str(9 * 512)


(root / ".work").mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=root / ".work") as tmp:
    assert check(root, tmp) == 0
    d = Path(tmp)
    check_inline(bin_dir/"yuta", d)
    check_records(d)
    check_wide(d)
    check_sorts(d)
    check_unused_capture(d)
    check_join(d)
    run("lake", "env", "lean", "--run", "Tests/PoolCalls.lean", d)
    run(bin_dir/"yuta-wasm", d/"switch", "Tests/Host/Switch.yuta", "--", "Switch.two", "Switch.three")
    run(bin_dir/"yuta-wasm", d/"probe", *word, "Tests/Host/Row.yuta",
        "research/scripts/execution-index/Probe.yuta", "--", "Probe.rowTest")
    walk = d/"Walk.yuta"
    walk.write_text("""Spec Walk {
      use Word; use Bytes;
      data N { 0; S(N) = 1; }
      fn walk(a: Bytes, k: N): N {
        match a { End => k; More(x,r) => match k { 0 => 0; S(i) => walk(r,1); }; }
      }
    }""")
    run(bin_dir/"yuta-wasm", d/"rows", *word, walk, "Tests/Host/Seek.yuta", "--", "Walk.walk", "Seek.has")
    plus = d/"Plus.yuta"
    plus.write_text("""Spec Plus {
      use Word; use Bytes;
      fn cat(a: Bytes, n: U64): Bytes {
        match a { End => End; More(x,r) => match less(add(n,0),2) {
          1 => More(x,cat(r,n)); 0 => More(9,r); }; }
      }
    }""")
    fold = d/"Fold.yuta"
    fold.write_text("""Spec Fold {
      use Word; use Bytes;
      fn join(xs: Bytes, k: U64): Bytes {
        match xs { End => End; More(y,ys) => match less(add(k,sub(1,1)),2) {
          1 => More(y,join(ys,k)); 0 => More(9,ys); }; }
      }
    }""")
    run(bin_dir/"yuta-wasm", d/"fixed", *word, plus, fold, "--", "Plus.cat", "Fold.join")
    run("node", "--input-type=module", "-e", """
import assert from "node:assert/strict";
import fs from "node:fs";
import {open} from "./Tests/Host/open.mjs";
const path = process.argv[1] + "/";
for (const i of [0,1,2,3,4]) {
  for (const ext of [1,2].includes(i) ? ["plain"] : ["plain","wasm"]) {
    const bytes = fs.readFileSync(path + i + "." + ext);
    const {f} = new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports;
    assert.deepEqual(f(), [i===3 ? 2n**32n+1n : 1n, i===3 ? 2n**32n+1n : 1n]);
  }
}
const s = open(path+"switch");
for (const key of ["Switch.two","Switch.three"])
  for (const n of [2n**32n,2n**32n+1n,2n**64n-1n]) assert.deepEqual(s.call(key,n),[2n]);
const p = open(path+"probe"), name="Probe.rowTest";
const a = p.call(name,...p.putBytes(Buffer.from([1,2])),7n,0n);
assert.deepEqual(p.get(p.functions[name].result,a),Buffer.from([1,2,7]));
const r = open(path+"rows");
for (const [fn,k] of [["Walk.walk",2n],["Seek.has",256n]])
  assert.deepEqual(r.call(fn,...r.putBytes(Buffer.from([0])),k),[1n]);
const fixed = open(path+"fixed");
for (const fn of ["Plus.cat","Fold.join"])
  for (const [k,want] of [[1n,[3,4]],[2n,[9,4]]]) {
    const out = fixed.call(fn,...fixed.putBytes(Buffer.from([3,4])),k);
    assert.deepEqual(fixed.get("bytes",out),Buffer.from(want));
  }
console.log("switch, index, walk, seek, fixed tests, duplicate destinations and pool calls OK");
""", d)
run("node", "Tests/Host/MoveShared.mjs")
