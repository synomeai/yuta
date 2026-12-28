import fs from "node:fs";
import assert from "node:assert/strict";
import { open } from "./open.mjs";

const { call, get, put, functions } = open(process.argv[2]);
const rows = fs.readFileSync(0, "utf8").trim().split("\n");
assert.equal(rows.length, 18);
for (const row of rows) {
  const [name, input, expected, run] = row.split(" ");
  const key = "Switch." + name;
  const { args, result } = functions[key];
  const words = call(key, ...put(args[0], BigInt(input)));
  const value = get(result, words);
  assert.equal(value.maker, expected, row);
  assert.equal(String(value.j), run, row);
}
console.log(rows.length, "wide switches agree with Meaning and run");
const raw = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(process.argv[2] + ".raw"))).exports;
for (const fn of ["byte", "lastByte", "wide", "lastWide"])
  assert.equal(raw[fn](2n ** 32n), 2n, fn);

for (const arms of [1, 2, 3, 4]) {
  for (const divide of [false, true]) {
    for (const mode of ["plain", "pool"]) {
      const file = `${process.argv[2]}.raw-${arms}-${divide}-${mode}`;
      const { probe } = new WebAssembly.Instance(new WebAssembly.Module(fs.readFileSync(file))).exports;
      if (divide && arms !== 2) assert.throws(probe, WebAssembly.RuntimeError);
      else assert.deepEqual(probe(), [1n, arms === 2 ? 1n : 0n, 0n]);
    }
  }
}
console.log("8 constructor switches agree with and without reuse");
