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
        text = "Library A { " + head + f" fn f0{param}:{ty} {{ {step} }} "
        for i in range(10):
            call = f"f{i}" + ("[T]" if param.startswith("[") else "") + "(" + prefix
            text += f"fn f{i+1}{param}:{ty} {{ {call}{call}x)) }} "
        check_case(text + end + " }", answer)

    # A different closure at each edge must not create a separate body for every path.
    text = """Library A {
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
    run("lake", "env", "lean", "--run", "Tests/PoolCalls.lean", d)
    run(bin_dir/"yuta-wasm", d/"switch", "Tests/Host/Switch.yuta", "--", "Switch.two", "Switch.three")
    run(bin_dir/"yuta-wasm", d/"probe", *word, "Tests/Host/Row.yuta",
        "research/scripts/execution-index/Probe.yuta", "--", "Probe.rowTest")
    walk = d/"Walk.yuta"
    walk.write_text("""Library Walk {
      use Word; use Bytes;
      data N { 0; S(N) = 1; }
      fn walk(a: Bytes, k: N): N {
        match a { End => k; More(x,r) => match k { 0 => 0; S(i) => walk(r,1); }; }
      }
    }""")
    run(bin_dir/"yuta-wasm", d/"rows", *word, walk, "Tests/Host/Seek.yuta", "--", "Walk.walk", "Seek.has")
    plus = d/"Plus.yuta"
    plus.write_text("""Library Plus {
      use Word; use Bytes;
      fn cat(a: Bytes, n: U64): Bytes {
        match a { End => End; More(x,r) => match less(add(n,0),2) {
          1 => More(x,cat(r,n)); 0 => More(9,r); }; }
      }
    }""")
    fold = d/"Fold.yuta"
    fold.write_text("""Library Fold {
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
