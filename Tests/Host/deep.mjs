// Use packed input directly. The JS value decoder also has a stack limit.
import assert from "node:assert/strict";
import { open } from "./open.mjs";

const [base, mode, size] = process.argv.slice(2);
const { wasm: w, call, putBytes, get } = open(base);
const n = Number(size), N = BigInt(n);
const start = w.top.value;
const check = (name, ...args) => {
  const before = performance.now();
  const answer = call("Deep." + name, ...args);
  console.log(name, n, Math.round(performance.now() - before), "ms", Number(w.top.value - start), "bytes");
  assert(start <= w.floor.value && w.floor.value <= w.low.value && w.low.value <= w.top.value);
  assert(w.top.value <= w.memory.buffer.byteLength);
  return answer;
};

if (mode === "tail") {
  assert.deepEqual(check(mode, N, 5n), [N + 5n]);
} else if (mode === "sum" || mode === "even") {
  // A left spine with an empty right subtree, or alternating Step and Next.
  const tree = mode === "sum", bytes = tree ? 32 : 16;
  w.memory.grow(Math.ceil(n * bytes / 65536));
  let v = new BigUint64Array(w.memory.buffer, Number(start), n * bytes / 8);
  let p = 0n;
  for (let i = n - 1, k = 0; i >= 0; --i, k += bytes / 8) {
    v[k] = tree || i % 2 === 0 ? 1n : 3n;
    v[k+1] = p;
    if (tree) v[k+2] = 3n;
    p = start + BigInt(k * 8);
  }
  w.top.value += BigInt(n * bytes);
  assert.deepEqual(check(mode, p), [tree ? 3n * N : N + N / 2n]);
  // Every input cell remains unchanged, including the empty sibling.
  v = new BigUint64Array(w.memory.buffer, Number(start), n * bytes / 8);
  for (let k = 0; k < v.length; k += bytes / 8) {
    if (v[k+1] !== (k ? start + BigInt(k * 8 - bytes) : 0n)) throw Error("changed link");
  }
} else {
  const input = Buffer.alloc(n);
  for (let i = 0; i < n; ++i) input[i] = i & 255;
  const args = putBytes(input);
  if (mode === "indirect") assert.deepEqual(check(mode, ...args), [N + 7n]);
  else if (mode === "wrap") {
    const out = check(mode, ...args);
    assert(get("bytes", out).equals(input.map(x => 255-x)));
  } else throw Error(mode);
  assert(get("bytes", args).equals(input));
}
