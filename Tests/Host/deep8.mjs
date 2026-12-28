import {readFileSync} from "node:fs";
import assert from "node:assert/strict";

for (const tag of [0, 1, 2, 4]) {
  for (const mode of ["before", 0, 1]) {
    const bytes = readFileSync(process.argv[2] + tag + "." + mode);
    const {run} = new WebAssembly.Instance(new WebAssembly.Module(bytes)).exports;
    if (tag === 0) assert.equal(run(), 11n);
    else assert.throws(() => run(), WebAssembly.RuntimeError);
  }
  console.log(tag, tag === 0 ? "11" : "trap");
}
