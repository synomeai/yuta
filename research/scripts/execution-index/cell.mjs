import assert from "node:assert/strict";
import fs from "node:fs";
import {open} from "../../../Tests/Host/open.mjs";

const base = process.argv[2];
const {reuse} = JSON.parse(fs.readFileSync(base+".json"));
assert.equal(reuse.direct,1);
const y = open(base);
const call = (name,...args) => y.call("Cell."+name,...args);
const state = y.functions["Cell.save"].result;
const initial = {maker:"Push",fields:[1n,0n,{maker:"Empty",fields:[]}]};
const [s] = y.put(state,initial);
const read = p => y.get(state,[p]).fields[0];
for (const n of [0n,1n,2n,3n,100000n]) {
  const expected = n % 2n ? 254n : 1n;
  const start = y.wasm.top.value;
  assert.deepEqual(call("after",n,s),[s]);
  assert.equal(y.wasm.top.value,start);
  assert.equal(read(call("later",n,s)[0]),expected);
  assert.equal(y.wasm.top.value-start,n ? 32n : 0n);
  assert.equal(read(s),1n);
  const mark = y.wasm.top.value;
  const [fn,t] = call("catchIt",n,s);
  assert.equal(t,s);
  assert.equal(y.wasm.top.value-mark,8n);
  assert.equal(read(call("test",n,1n)[0]),expected);
}
console.log("Cell OK",reuse);
