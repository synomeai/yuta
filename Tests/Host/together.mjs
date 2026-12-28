// The calls of together.py in one memory: together.mjs BASE CALLS. The outside gives the
// same rows again, and what it has is never changed.
import fs from "node:fs";
import { open } from "./open.mjs";
const y = open(process.argv[2]); let bad = 0, calls = 0;
const hex = (w) => y.get("bytes", w).toString("hex");
for (const [f, rows, x, want] of JSON.parse(fs.readFileSync(process.argv[3]))) {
  const given = rows.map((b) => y.putBytes(Buffer.from(b))), right = Buffer.from(want).toString("hex");
  const got = [0, 1].map(() => y.call(f, ...given.flat(), BigInt(x)));
  // What a call gave is given to it again too.
  if (f.startsWith("Random.f")) y.call(f, ...got[0], ...got[0], ...got[1], 1n);
  calls += 2;
  const same = given.every((w, k) => hex(w) === Buffer.from(rows[k]).toString("hex"));
  if ((!same || got.some((g) => hex(g) !== right)) && ++bad < 4) console.log(f, rows, x, "want", right, "got", got.map(hex), same ? "" : "and the arguments changed");
}
console.log(`rows together: ${calls} calls, ${bad} differ`);
process.exitCode = bad ? 1 : 0;
