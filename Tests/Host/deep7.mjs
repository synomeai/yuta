import {readFileSync} from "node:fs";
import assert from "node:assert/strict";
const kept = new WebAssembly.Module(readFileSync(process.argv[2] + "param"));
assert.equal(new WebAssembly.Instance(kept).exports.run(1n), 7n);
for (const tag of [0, 2**32, 2, 2**32+1, 2**32-1]) {
  const answers = ["before", 0, 1].map(mode => {
    const bytes = readFileSync(process.argv[2] + tag + "." + mode);
    const module = new WebAssembly.Module(bytes);
    const {run} = new WebAssembly.Instance(module).exports;
    if (tag % 2**32 >= 2) {
      assert.throws(() => run(0n), WebAssembly.RuntimeError);
      return "trap";
    }
    return run(0n);
  });
  console.log(tag, ...answers);
  assert.deepEqual(answers, Array(3).fill([7n, 8n][tag % 2**32] ?? 'trap'));
}
