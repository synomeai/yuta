import assert from "node:assert/strict";
import {open} from "../../../Tests/Host/open.mjs";

const y = open(process.argv[2]);
const sig = name => y.functions["Probe." + name];
const call = (name, ...args) => y.call("Probe." + name, ...args);
const result = (name, ...args) => y.get(sig(name).result, call(name, ...args));
for (const flag of [0n,1n]) {
  for (const a of [[1,2], [], [1], [0,255,42], Array(4096).fill(23)]) {
    const got = result("rowTest", ...y.putBytes(Buffer.from(a)), 7n, flag);
    assert.deepEqual(got, Buffer.from([...a,7]));
  }
}
const full = n => ({maker:"Full", j:1, fields:[n]});
const [s] = y.put(sig("later").args[0], full(1n));
const a = y.putBytes(Buffer.from([1,2]));
assert.equal(result("readAfter",s,7n),1n);
assert.deepEqual(result("write",s,7n).pair,[7n,full(254n)]);
for (const f of ["local","back","lawTest"])
  assert.deepEqual(result(f,s,7n).pair,[7n,full(1n)]);
assert.deepEqual(result("polyTest",s,...a).pair,[Buffer.from([1,2]),full(1n)]);
assert.deepEqual(result("ptr",...call("mk"),s,7n).pair,[7n,full(1n)]);
assert.deepEqual(result("ctor",s,7n).fields,[full(1n)]);
assert.deepEqual(call("pair",s),[s]);
for (const f of ["num","numeric","g","ghostTest","letGhost","pairG","pairE"])
  assert.deepEqual(call(f,7n),[7n]);
assert.deepEqual(call("letErase",7n),[7n]);
assert.deepEqual(call("plain",7n),[7n,7n]);
assert.deepEqual(call("via",7n,0n),[7n]);

const depth = 64;
let n = {maker:"Z",fields:[]};
for (let i=0; i<depth; ++i) n = {maker:"S",fields:[n]};
const [p] = y.put(sig("deep").args[0],n);
assert.deepEqual(result("measure",p,s,7n).pair,[7n,full(1n)]);
assert.deepEqual(call("recTest",p,s),[s]);
assert.deepEqual(call("rep",p,7n),[7n]);
assert.deepEqual(call("indirect",...call("makeMixed"),7n),[7n]);
assert.deepEqual(call("allModes",p,7n),[7n]);
assert.deepEqual(call("generics",7n,...a),[1n,...a]);
assert.deepEqual(call("single",s),[1n,s]);
assert.deepEqual(call("separate",s,7n),[7n,s]);
assert.deepEqual(call("ghostLaw",7n,s),[7n,s]);
assert.deepEqual(call("layout",s,0n,...a,7n),[...a,7n,s]);
assert.deepEqual(call("layout",s,1n,...a,7n),[0n,0n,0n,s]);
for (const [name,args,words,apply] of [
  ["later",[s],0,"useFn"], ["deep",[p,s],0,"useFn"],
  ["ghostPartial",[1n],0,"useFn"], ["eraseTest",[1n],0,"useE"],
  ["keep",[...a,s],2,"useBytes"]
]) {
  const start = y.wasm.top.value;
  const [fn,x] = call(name,...args);
  assert.equal(y.wasm.top.value-start, BigInt(8*(1+words)), name);
  assert.equal(x, args.at(-1));
  assert.deepEqual(call(apply,fn,7n), words ? a : [7n]);
}
assert.deepEqual(call("useFn",call("capture",s)[0],7n),[7n]);
console.log("Probe OK");
