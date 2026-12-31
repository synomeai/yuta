// Run with node Tests/runtime.mjs. Only memory, two globals and reset are needed.
import assert from "node:assert/strict";
import { instantiate } from "../Yuta/Runtime/values.mjs";
import { caller, Refused } from "../Yuta/Runtime/text.mjs";
import * as memory from "../Yuta/Runtime/move.mjs";
import { serve } from "../Yuta/Runtime/worker-function.mjs";

const module = new WebAssembly.Module(Uint8Array.of(
  0,97,115,109,1,0,0,0, 1,4,1,96,0,0, 3,2,1,0, 5,3,1,0,1,
  6,11,2,126,1,66,32,11,126,0,66,8,11,
  7,36,4,6,...Buffer.from("memory"),2,0,3,...Buffer.from("top"),3,0,
  9,...Buffer.from("dataStart"),3,1,5,...Buffer.from("reset"),0,0,
  10,8,1,6,0,66,32,36,0,11
));
const types = {
  num: { words: 1, below: "18446744073709551616" }, bytes: { words: 2, bytes: ["Nil", "Cons"] },
  unit: { words: 0, record: true, makers: [["Unit", []]] },
  pair: { words: 3, pair: ["num", "bytes"] },
  box: { words: 1, makers: [["Empty", []], ["Box", [null, "unit", "pair"]]] },
  alias: { words: 1, makers: [null, ["Box", ["pair"]]] },
  shared: { words: 2, pair: ["box", "alias"] },
  entry: { words: 4, record: true, makers: [["Entry", ["num", null, "pair"]]] },
  wrap: { words: 1, makers: [["Empty", []], ["Wrap", ["num", "entry", "num"]]] },
  duo: { words: 2, pair: ["wrap", "wrap"] },
};
const { wasm, put, get, move } = instantiate(module, { types, closures: [] }, memory);
const value = { maker: "Box", j: 1, fields: [
  { maker: "Unit", j: 0, fields: [] }, { pair: [23n, Uint8Array.of(4, 5, 6)] }
] };
assert.deepEqual(put("box", { j: 0, fields: [] }), [0n]);
const [p] = put("box", value);
assert.deepEqual(get("box", [p]), value);
const stats = {};
const roots = move("shared", [p, p], stats);
assert.deepEqual(roots, [32n, 32n]);
assert.deepEqual(stats, { reads: 4, steps: 6, cells: 1, writes: 4, arrays: 1, bytes: 40 });
assert.deepEqual(get("box", roots), value);

// A program can grow memory between host operations, detaching the old view.
wasm.memory.grow(1);
assert.deepEqual(get("box", move("shared", roots)), value);

// An incompatible interpretation of the same pointer must fail before reset.
types.alias.makers[1][1] = ["num"];
const before = wasm.memory.buffer.slice(0);
assert.throws(() => move("shared", roots), /conflicting cell layout/);
assert.deepEqual(wasm.memory.buffer, before);
assert.equal(wasm.top.value, 72n);

// Text omits erased indices, but retains named values with zero physical words.
const echo = caller({ functions: { echo: { args: ["box"], result: "box" } },
  types, wasm, put, get, call: (_, ...words) => words });
for (const input of ["Empty", "Box(Unit, (18446744073709551615, Cons(255, Nil)))"])
  assert.equal(echo([input]), input);
for (const input of ["Unknown", "Box((0, Nil))", "Box(Unit, (01, Nil))",
  "Box(Unit, (18446744073709551616, Nil))", "Box(Unit, (0, Cons(256, Nil)))"])
  assert.throws(() => echo([input]), Refused);
assert.equal(wasm.top.value, 32n);

const batch = (one, body) => serve(one, new Request("http://localhost/", { method: "POST", body }));
const rows = await batch(xs => JSON.stringify(xs), "\n\ta\t\n\nb\tc");
assert.equal(await rows.text(), '["","a",""]\n["b","c"]\n');
const refused = await batch(echo, "Empty\nUnknown\n");
assert.equal(refused.status, 400);
assert.equal(await refused.text(), "expected a constructor of box\n");
const failure = new Error("trap");
await assert.rejects(batch(() => { throw failure; }, "x"), failure);

// The record and its pair stay inline, even between fields of a tagged cell.
wasm.reset();
const entry = { maker: "Entry", j: 0, fields: [11n, value.fields[1]] };
assert.deepEqual(put("entry", entry), [11n, 23n, 32n, 35n]);
wasm.reset();
const wrap = { maker: "Wrap", j: 1, fields: [7n, entry, 99n] };
assert.deepEqual(put("wrap", wrap), [40n]);
const heap = new DataView(wasm.memory.buffer);
assert.deepEqual(Array.from({ length: 7 }, (_, i) => heap.getBigUint64(40 + 8 * i, true)),
  [1n, 7n, 11n, 23n, 32n, 35n, 99n]);
assert.equal(wasm.top.value, 96n);
assert.deepEqual(get("wrap", [40n]), wrap);
assert.deepEqual(get("duo", [0n, 40n]), { pair: [{ maker: "Empty", j: 0, fields: [] }, wrap] });

// A malformed width must never let a bytes field use its sibling as the end.
types.short = { words: 2, record: true, makers: [["Short", ["num", "bytes"]]] };
types.bad = { words: 3, pair: ["short", "num"] };
assert.throws(() => get("bad", [11n, 64n, 68n]), /field exceeds its row/);
