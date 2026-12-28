import assert from "node:assert/strict";
import {open} from "./open.mjs";

const [base, mode = "test"] = process.argv.slice(2);
const shape = x => typeof x === "bigint" ? x : x.pair ? x.pair.map(shape) :
  [x.j, ...x.fields.map(shape)];
const runs = mode === "old" ? [1,2,3,1000,100000] :
  [0,1,2,3,1000,100000,...(mode === "long" ? [10000000] : [])];
for (const [f,width] of [["tree",64],["heaps",64],["two",48],["cells",80],["mutual",40]]) {
  for (const n of runs) {
    const y = open(base);
    const name = "Forest."+f, start = y.wasm.top.value;
    const t = performance.now();
    const ret = y.call(name, BigInt(n));
    const ms = performance.now()-t;
    const used = Number(y.wasm.top.value-start);
    const a = 1n+BigInt(n), b = 2n+BigInt(n);
    const expected = {
      tree: [2,[1,b],a,[1,b+1n]],
      heaps: [2,[1,n%2 ? b : a],0n,[1,n%2 ? a : b]],
      two: n === 0 ? [[1,1n,[0]],[1,2n,[0]]] :
        [[0],[1,n%2 ? 2n : 1n,[1,n%2 ? 1n : 2n,[0]]]],
      cells: [1,[1,a],[1,[1,b],[0]]],
      mutual: [1,[3,a,[0]]],
    };
    assert.deepEqual(shape(y.get(y.functions[name].result,ret)), expected[f]);
    if (n >= 1000) console.log(f,n,used,y.wasm.memory.buffer.byteLength,ms.toFixed(2));
    if (mode !== "old") assert.equal(used,width,name+" n="+n);
  }
}
