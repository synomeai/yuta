// Tags just below and above the former boundary, as immediates and in cells.
import assert from "node:assert/strict";
import { open } from "./open.mjs";

const { functions, types, wasm, put, get, move, call } = open(process.argv[2]);
const type = functions["Many.is"].args[0];
const count = types[type].makers.length;
assert.equal(count, 1101);
assert.equal(wasm.dataStart.value, 1104n);
assert.ok(wasm.dataStart.value <= wasm.top.value);
assert.deepEqual(call("Many.go", 0n, 1n), [0n]);
const tag = j => ({ maker: "C" + j, j, fields: [] });
for (const v of [tag(1023), tag(1024), tag(1072), tag(1099),
                 { maker: "Pair", j: 1100, fields: [tag(1024), tag(1099)] }]) {
  let words = put(type, v);
  for (let i = 0; i < 3; i++) {
    assert.deepEqual(get(type, words), v);
    assert.deepEqual(call("Many.is", ...words), [v.fields.length ? 1n : 0n]);
    words = move(type, words);
  }
}
console.log("constructor tags: 1023 through 1100, nested cells and moves passed");
