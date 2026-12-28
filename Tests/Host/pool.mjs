import assert from "node:assert/strict";
import fs from "node:fs";
import {open} from "./open.mjs";

const base = process.argv[2];
const y = open(base);
const report = JSON.parse(fs.readFileSync(base + ".json")).reuse;
assert.ok(report.guarded >= 2 && report.workers >= 4, JSON.stringify(report));
const top = () => y.wasm.top.value;
const one = (f, ...args) => y.call("Pool." + f, ...args)[0];
const entries = p => {
  const v = new DataView(y.wasm.memory.buffer);
  const word = i => v.getBigUint64(Number(p) + i*8, true);
  const out = [];
  while (p) {
    assert.ok(out.length < 8);
    assert.equal(word(0), 1n);
    out.push([word(1), word(2)]);
    p = word(3);
  }
  return out;
};
for (let n of [0,1,2,7,8,9,10,17,1000,100000]) {
  const start = top(), t = one("bench", BigInt(n));
  assert.equal(top()-start, 32n * BigInt(Math.min(8,n)));
  const expected = Array.from({length: Math.min(8,n)}, (_,i) =>
    [BigInt((n-1-i)%8), BigInt(n-1-i)]);
  assert.deepEqual(entries(t), expected);
  const next = top(), seeded = one("seed", BigInt(n), 77n);
  assert.equal(top()-next, 32n * BigInt(Math.min(8,Math.max(1,n))));
  assert.deepEqual(entries(seeded), n ? expected : [[0n,77n]]);
  const r = one("remove", t, 0n);
  assert.deepEqual(entries(r), expected.filter(([k]) => k !== 0n));
  const u = one("cycle", 9n, t, 0n, 0n);
  assert.deepEqual(entries(u), [[0n,8n], ...Array.from({length:7}, (_,i) => [7n-BigInt(i),7n-BigInt(i)])]);
  assert.deepEqual(entries(t), expected);
  // An entry may rewind the arena. A stale global head would point into it.
  y.wasm.reset();
}
// With a shared constructor at an incoming edge, reject transfer even
// though each source occurrence was used linearly.
const shared = process.argv[3];
const blocked = JSON.parse(fs.readFileSync(shared + ".json")).reuse;
assert.ok(blocked.blocked > 0 && blocked.workers === 0, JSON.stringify(blocked));
const z = open(shared);
for (const n of [1n,2n,8n,17n]) {
  const [p,q] = z.call("Pool.shared", n, 77n);
  const ty = z.types[z.functions["Pool.shared"].result].pair[0];
  assert.deepEqual(z.get(ty,[p]).fields.slice(0,2), [(n-1n)%8n,n-1n]);
  assert.deepEqual(z.get(ty,[q]).fields.slice(0,2), [0n,77n]);
}
console.log("pool: bounded table, cross-call transfer, external roots and CSE OK");
