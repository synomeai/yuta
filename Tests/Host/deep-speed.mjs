// Compare two modules in the same process, alternating the order every round.
import assert from "node:assert/strict";
import { open } from "./open.mjs";
const pair = process.argv.slice(2,4).map(base => open(base).wasm);
const start = pair.map(w => w.top.value);
const median = a => a.toSorted((x,y) => x-y)[Math.floor(a.length/2)];
for (const [key, arg, expected] of [["fib",32n,2178309n],["search",100000n,3195300695789872688n]]) {
  const times = [[],[]];
  for (let i = 0; i < 56; ++i) for (const j of [i%2,1-i%2]) {
    const w = pair[j];
    if (w.reset) w.reset();
    else w.top.value = w.floor.value = w.low.value = start[j]; // pre-Deep baseline
    const t = performance.now();
    const y = w["Deep." + key](arg);
    const elapsed = performance.now() - t;
    assert.equal(y, expected);
    if (i >= 11) times[j].push(elapsed);
  }
  const [a,b] = times.map(median);
  if (process.argv[4] === "--samples") console.log(JSON.stringify([key, ...times]));
  else console.log(key, a.toFixed(2), b.toFixed(2), (b/a).toFixed(3));
}
