// A live row piece, saved callers, immutable tree cells, and reuse of top.
import assert from "node:assert/strict";
import { open } from "./open.mjs";
const { wasm: w, functions, putBytes, get, call, move } = open(process.argv[2]);
const start = w.top.value;
const bytesType = functions["Deep.wrap"].result;
const lengths = [63,64,65,66,127,4095,4096,4097,16384];
let checks = 0;
for (let round = 0; round < 12; ++round) {
  // Reclaim the previous invocation's entire heap. A stale link to its free
  // list would now alias either the sentinel cells or the next input.
  move(bytesType, [0n, 0n]);
  assert.equal(w.top.value, start);
  assert.equal(w.floor.value, start);
  assert.equal(w.low.value, start);
  const n = 5000, size = 32 * n;
  if (w.memory.buffer.byteLength < Number(start) + size) w.memory.grow(3);
  const cells = new BigUint64Array(w.memory.buffer, Number(start), 4*n);
  let p = 0n;
  for (let i = 0; i < n; ++i) {
    cells.set([1n,p,BigInt(i),0n], 4*i);
    p = start + BigInt(32*i);
  }
  const snapshot = cells.slice();
  w.top.value += BigInt(size);
  const sum = [BigInt(n*(n-1)/2)];
  assert.deepEqual(call("Deep.sum", p), sum);
  const peak = w.top.value;
  assert(peak > start + BigInt(size));
  for (let i = 0; i < 40; ++i) {
    assert.deepEqual(call("Deep.sum", p), sum);
    assert.equal(w.top.value, peak);
  }
  const rows = [];
  for (let i = 0; i < lengths.length; ++i) {
    const bytes = Buffer.alloc(lengths[(i+round)%lengths.length]);
    for (let j = 0; j < bytes.length; ++j) bytes[j] = j*47+round;
    const input = putBytes(bytes);
    rows.push([input, bytes], [call("Deep.wrap", ...input), bytes.map(x => 255-x)]);
    const floor = w.floor.value, low = w.low.value;
    assert.deepEqual(call("Deep.sum", p), [BigInt(n*(n-1)/2)]);
    assert.equal(w.floor.value, floor);
    assert.equal(w.low.value, low);
    assert(start <= floor && floor <= low && low <= w.top.value && w.top.value <= w.memory.buffer.byteLength);
    assert.deepEqual(new BigUint64Array(w.memory.buffer, Number(start), 4*n), snapshot);
    for (const [args, want] of rows) {
      assert(get(bytesType, args).equals(want));
      ++checks;
    }
  }
  // The live bytes now cover every old frame. The next call must allocate
  // its own frames above them, even if the corresponding size was cached.
  const sentinel = Buffer.alloc(Number(w.top.value - start), 0xa5);
  const kept = move(bytesType, putBytes(sentinel));
  assert.equal(w.floor.value, start);
  assert.equal(w.low.value, start);
  const input = putBytes(Buffer.alloc(10000, 1));
  assert(get(bytesType, call("Deep.wrap", ...input)).equals(Buffer.alloc(10000, 254)));
  assert(get(bytesType, kept).equals(sentinel));
}
w.reset();
assert.deepEqual(call("Deep.fib", 32n), [2178309n]);
assert.deepEqual(call("Deep.search", 100000n), [3195300695789872688n]);
console.log("live rows", checks, "checks, tree and free interval unchanged");
