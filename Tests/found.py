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
console.log("switch, index, walk, seek, duplicate destinations and pool calls OK");
""", d)
run("node", "Tests/Host/MoveShared.mjs")
