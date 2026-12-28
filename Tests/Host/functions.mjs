// Functions as words, at types with other words: functions.mjs BASE (see Functions.yuta).
import assert from "node:assert/strict";
import { open } from "./open.mjs";

const { functions, put, get, move, call } = open(process.argv[2]);
const run = (name, x, a) => {
  const { args, result } = functions[name];
  const { pair: [u, v] } = get(result, call(name, ...put(args[0], x), ...put(args[1], Buffer.from(a))));
  return `${u} ${v}`;
};
const want = [["Main.far", "", "0 "], ["Main.far", "a", "65 a"], ["Main.far", "abc", "7 abc"],
  ["Main.none", "", "null 65"], ["Main.none", "a", "null 65"], ["Main.none", "abc", "null 65"]];
let bad = 0;
for (const [name, a, out] of want) {
  let got;
  try { got = run(name, 65n, a); } catch (e) { got = `${e}`; }
  if (got !== out) { bad++; console.log(`${name}(65, "${a}") is ${got} instead of ${out}`); }
}
// A function, with what it caught, after a few moves.
const { args: [bytes], result: kept } = functions["Main.held"];
for (const a of ["", "a", "abc"]) {
  const far = Buffer.concat([Buffer.from(a), Buffer.from("!")]);
  let held = call("Main.held", ...put(bytes, Buffer.from(a)));
  for (let i = 0; i < 3; i++) held = move(kept, held);
  const got = get(bytes, call("Main.call", ...held, ...put(bytes, Buffer.from("!"))));
  if (!got.equals(far)) { bad++; console.log(`held(${a}) gives ${got}`); }
}
for (const name of ["Layout.pair", "Layout.same"]) {
  const { result } = functions[name];
  let words = call(name);
  for (let i = 0; i < 3; ++i) {
    assert.equal(words[0] === words[1], name === "Layout.same");
    assert.deepEqual(get(result, words).pair.map(v => v.maker),
      name === "Layout.same" ? ["S", "S"] : ["S", "C"]);
    words = move(result, words);
  }
}
console.log(`functions as words: ${want.length + 3} calls, ${bad} differ`);
process.exitCode = bad ? 1 : 0;
