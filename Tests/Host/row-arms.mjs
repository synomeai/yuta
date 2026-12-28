import {open} from "./open.mjs";
import fs from "node:fs";
import assert from "node:assert/strict";
const m = open(process.argv[2]);
const samples = JSON.parse(fs.readFileSync(0, "utf8"));
let bad = 0;
for (const [name, bytes, args, want] of samples) {
  const [got] = m.call(name, ...m.putBytes(Buffer.from(bytes)), ...args.map(BigInt));
  if (got !== BigInt(want) && ++bad <= 3) console.error(name, bytes, args, want, got);
}
console.log("row arms:", samples.length, "calls,", bad, "differ");
assert.equal(bad, 0);
