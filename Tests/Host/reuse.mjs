import assert from "node:assert/strict";
import {open} from "./open.mjs";

const y = open(process.argv[2]);
const call = (f, ...args) => y.call("Reuse." + f, ...args);
const one = (f, ...args) => call(f, ...args)[0];
const read = p => one("read", p);
const top = () => y.wasm.top.value;
const result = (f, ...args) => y.get(y.functions["Reuse." + f].result, call(f, ...args));

for (const length of [0, 1, 2, 3, 17, 1000]) {
  const a = y.putBytes(Buffer.alloc(length)), n = BigInt(length);
  const [p, q] = call("twice", 7n);
  assert.deepEqual(call("twins", ...a, 7n).map(read), [7n+n, 7n]);
  assert.deepEqual(call("together", ...a, 7n).map(read), [7n+2n*n, 7n+n]);
  const [b, f] = call("delayed", ...a, 7n);
  assert.equal(read(b), 7n+n);
  assert.equal(one("force", f), 7n);
  assert.equal(read(one("erased", p)), 7n);
  for (let j = 0; j < 2; ++j) {
    const start = top();
    const r = one("spin", ...a, p);
    assert.equal(top()-start, n ? 16n : 0n);
    assert.equal(read(r), 7n+n);
    assert.equal(read(p), 7n);
    assert.equal(read(q), 7n);
  }
  // The new cell can be returned. A later call starts with a fresh local.
  const start = top(), s = one("bench", n);
  assert.equal(top()-start, n ? 24n : 0n);
  if (n) {
    const k = one("churn", 3n, s);
    const get = p => y.get(y.functions["Reuse.bench"].result, [p]).fields[0];
    assert.equal(get(s), n);
    assert.equal(get(k), n+3n);
  } else assert.equal(s, 0n);
}
// grow retains the child. Check allocation first to avoid
// recursively decoding a cycle if a future change accepts grow.
const start = top(), grown = call("grow", 4n, 0n);
assert.equal(top()-start, 96n);
let s = y.get(y.functions["Reuse.grow"].result, grown);
for (let i = 0; i < 4; ++i) {
  assert.equal(s.fields[0], 1n);
  s = s.fields[1];
}
assert.equal(s.maker, "Empty");
assert.deepEqual(call("shift", 3n, 0n, 0n).map(read), [2n, 1n]);
const v = y.put(y.functions["Reuse.vary"].args[1], {maker: "Short", fields: [9n]});
const mark = top();
assert.deepEqual(result("vary", 4n, ...v).fields, [11n]);
assert.equal(top()-mark, 40n); // one private Long and one Short
assert.deepEqual(y.get(y.functions['Reuse.vary'].args[1],v).fields,[9n]);
// Park on one iteration, spend on the next, reset on every host call.
for (const n of [0n,1n,2n,3n,1000n]) {
  y.wasm.reset();
  const before = top();
  assert.equal(read(one("alternate", n, 0n)), n % 2n);
  assert.equal(top() - before, n ? 16n : 0n);
}
console.log("reuse: private loop cells, captures, aliases, indices and rejected edges OK");
