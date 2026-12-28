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


(root / ".work").mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=root / ".work") as tmp:
    assert check(root, tmp) == 0
    d = Path(tmp)
    run("lake", "env", "lean", "--run", "Tests/PoolCalls.lean", d)
    run(bin_dir/"yuta-wasm", d/"switch", "Tests/Host/Switch.yuta", "--", "Switch.two", "Switch.three")
    run(bin_dir/"yuta-wasm", d/"probe", *word, "Tests/Host/Row.yuta",
        "research/Index/Probe.yuta", "--", "Probe.rowTest")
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
