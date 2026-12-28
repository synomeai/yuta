// Functions on rows of bytes against plain JavaScript, many calls in one memory, and
// every value made before is still what it was: rows.mjs BASE ALIAS.
import assert from "node:assert/strict";
import { open } from "./open.mjs";
const n = open(process.argv[2]); let s = 7; const r = (k) => { s = (Math.imul(s, 1103515245) + 12345) >>> 0; return (s >>> 8) % k; };
const bytes = (k) => Buffer.from(Array.from({ length: r(k) }, () => (r(3) ? r(12) : r(256))));
const js = { "Main.flips": (a) => a.map((x) => 255 - x), "Main.rev": (a, b) => Buffer.concat([Buffer.from(a).reverse(), b]), "Main.cat": (a, b) => Buffer.concat([a, b]), "Main.find": (a) => { const i = a.indexOf(10); return i < 0 ? Buffer.alloc(0) : a.subarray(i); },
  "Main.nth": (a, i) => BigInt(a[Number(i)] ?? 0), "Main.set": (a, i, v) => { const b = Buffer.from(a); if (i < b.length) b[Number(i)] = Number(v); return b; }, "Row.neg": (a) => a.map((x) => 255 - x),
  "Row.hist": (a, z) => { const b = Buffer.from(z); for (const x of a) if (x < b.length) b[b.length - 1 - x]++; return b; }, "Main.hist": (a, z) => { const b = Buffer.from(z); for (const x of a) if (x < b.length) b[x]++; return b; }, "Main.sum": (a, x) => BigInt.asUintN(64, a.reduce((p, q) => p + BigInt(q), x)) };
const set = js["Main.set"];
Object.assign(js, { "Index.peek": js["Main.nth"], "Index.poke": set, "Index.drop": (a) => a, "Index.rest": (a) => a.subarray(1),
  "Index.two": (n, i, x, j, y) => { const a = Buffer.alloc(Number(n), 7); return [set(set(a, i, x), j, y).reverse(), set(a, j, x).reverse()]; } });
// The first byte of b in a row right before the row of b.
const next = (f) => (b) => (b.length ? f(b, b[0]) : b), two = Buffer.from([2]);
Object.assign(js, { "Next.new": next((b) => Buffer.concat([b, two, Buffer.from([1])])), "Next.same": next((b, x) => Buffer.concat([b, two, Buffer.from([x])])), "Next.last": next((b, x) => Buffer.concat([Buffer.from([x]), b, two])) });
const pool = [Buffer.alloc(0)]; const words = { n: [[0n, 0n]] };
const start = n.wasm.top.value; let bad = 0, calls = 0; const names = Object.keys(js);
for (let t = 0; t < 60000; t++) {
  const f = names[r(names.length)], ty = n.functions[f].args, a = { n: [] }, v = [];
  for (const u of ty) {
    if (u.startsWith("bytes")) { if (r(3) === 0) { const b = bytes(r(5) ? 12 : 200); pool.push(b); words.n.push(n.putBytes(b)); } const k = pool.length - 1 - r(Math.min(pool.length, 40)); v.push(pool[k]); a.n.push(...words.n[k]); }
    else { const x = u === ty.at(-1) && (f === "Main.set" || f === "Index.poke") ? r(256) : r(4) ? r(15) : r(200); v.push(BigInt(x)); a.n.push(BigInt(x)); }
  }
  const want = js[f](...v), x = n.call(f, ...a.n); calls++;
  // The free part lies in the memory, and behind the tables.
  const { low, floor, top, memory } = n.wasm;
  if (!(start <= floor.value && floor.value <= low.value && low.value <= top.value && top.value <= memory.buffer.byteLength) && ++bad < 6) console.log("free part", floor.value, low.value);
  if (Array.isArray(want)) {
    const got = n.get(n.functions[f].result, x).pair;
    if (!want.every((b, k) => b.equals(got[k])) && ++bad < 6) console.log(f, v, "want", want, "new", got);
    continue;
  }
  const row = Buffer.isBuffer(want); const gx = row ? n.get("bytes", x) : x[0];
  const eq = (g) => (row ? want.equals(g) : BigInt.asUintN(64, g) === want);
  if (!eq(gx)) { if (++bad < 6) console.log(f, v, "want", want, "new", gx); }
  if (row && want.length < 2000) { pool.push(want); words.n.push(x); }
  // Every value made before is still what it was.
  if (t % 2000 === 0) pool.forEach((p, k) => { if (!p.equals(n.get("bytes", words.n[k]))) { if (++bad < 6) console.log("changed", k, p, n.get("bytes", words.n[k])); } });
}
// After a Wasm allocation, move just the live slices. A prefix and a suffix
// overlap, so their shared byte must have the same new address.
const bytesType = n.functions["Main.flips"].result;
const pairType = n.functions["Index.two"].result;
const [a, e] = n.call("Main.flips", ...n.putBytes(Buffer.from([1, 2, 3])));
assert.ok(n.wasm.low.value > start);
const moved = n.move(pairType, [a, e - 1n, a + 1n, e]);
assert.equal(moved[0] + 1n, moved[2]);
assert.deepEqual(n.get(pairType, moved).pair, [Buffer.from([254, 253]), Buffer.from([253, 252])]);
for (const value of [moved.slice(0, 2), [0n, 0n]]) {
  const want = n.get(bytesType, value);
  const got = n.move(bytesType, value);
  assert.equal(n.wasm.floor.value, start);
  assert.equal(n.wasm.low.value, start);
  assert.ok(start <= n.wasm.top.value && n.wasm.top.value <= n.wasm.memory.buffer.byteLength);
  assert.deepEqual(n.get(bytesType, got), want);
}
// A row that is written shares its bytes with nothing: not with what it was made from,
// and not with the row of the same call before it.
const y = open(process.argv[3]);
for (const [f, want] of [["Alias.copyOf", "0403024d 01020304"], ["Alias.two", "0102034d 01020304"],
  ["Share.field", "0102034d 01020304"], ["Share.capture", "0102034d 01020304"]]) {
  const got = y.get(y.functions[f].result, y.call(f, ...y.putBytes(Buffer.from([1, 2, 3, 4])))).pair.map((b) => b.toString("hex")).join(" ");
  calls++;
  if (got !== want) { bad++; console.log(f, "gives", got, "instead of", want); }
}
// One cell for the two equal calls to copy(S(E)).
{
  const f = y.functions["CopyCell.go"];
  const arg = y.put(f.args[0], {maker: "S", fields: [{maker: "E", fields: []}]});
  const start = y.wasm.top.value;
  const result = y.call("CopyCell.go", ...arg);
  const used = y.wasm.top.value - start;
  const pair = y.get(f.result, result).pair;
  calls++;
  if (used !== 16n || !pair.every(x => x.maker === "S" && x.fields[0].maker === "E")) {
    bad++; console.log("copy(S(E))", pair, used);
  }
}
// The two equal build calls reach a row constructor through an indirect call.
for (const xs of [[], [1], [1, 2, 3]]) {
  const a = Buffer.from(xs), changed = Buffer.from(xs);
  if (changed.length) changed[changed.length - 1] = 77;
  const f = "Fresh.broken";
  const [left, right] = y.get(y.functions[f].result, y.call(f, ...y.putBytes(a), 77n)).pair;
  calls++;
  if (!changed.equals(left) || !a.equals(right)) { bad++; console.log(f, xs, left, right); }
}
console.log(`rows: ${calls} calls, ${bad} differ`);
process.exitCode = bad ? 1 : 0;
