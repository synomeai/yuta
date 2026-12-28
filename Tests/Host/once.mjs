import assert from "node:assert/strict";
import {open} from "./open.mjs";
const base = process.argv[2];
for (const bit of [0n,1n]) {
  for (const n of [0n,1n,2n,17n,100000n]) {
    const y = open(base);
    const start = y.wasm.top.value;
    const ret = y.call("Once.bench",n,bit);
    const out = y.get(y.functions["Once.bench"].result,ret);
    const bytes = y.wasm.top.value-start;
    assert.equal(out.j, n === 0n ? 0 : 1);
    if (n) assert.equal(out.fields[0],n);
    if (process.argv[3] === "measure") console.log(bit,n,bytes);
    else assert.equal(bytes, n > 1n ? 32n : 16n*n);
  }
}
console.log("one-shot projection: both closures OK");
