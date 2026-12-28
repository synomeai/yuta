import fs from "node:fs";
import assert from "node:assert/strict";

const w = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(process.argv[2]))).exports;
const bytes = new Uint8Array(w.memory.buffer);
const view = new DataView(w.memory.buffer);
for (let shift = 0; shift < 32; shift++) {
  w.reset();
  const at = 1200 + shift;
  w.floor.value = 1024n;
  w.low.value = 1100n;
  w.top.value = BigInt(at);
  bytes.fill(0x55, 1024, at);
  const a = BigInt(at);
  assert.deepEqual(w.frames(), [a,a+16n,a+40n,33n,22n,11n,a+16n,a,a+40n]);
  assert.equal(w.top.value, a+56n);
  assert.equal(w.low.value, 1100n);
  assert.equal(w.floor.value, 1024n);
  assert.ok(bytes.subarray(1024, at).every(x => x === 0x55));
  assert.deepEqual(Array.from({length: 7}, (_, i) => view.getBigUint64(at+8*i,true)),
                   [2n,55n,3n,44n,44n,2n,66n]);
}
console.log("32 layouts, 2 buckets and 3 releases per call passed");
// Same signature. The hint is useful only when the actual header agrees.
assert.equal(w.via(5n), 11n);
assert.equal(w.via(6n), 12n);
