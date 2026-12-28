// Arithmetic of Word and Decimal as WebAssembly, at the ends of the types and at
// random numbers: numbers.mjs BASE.
import { open } from "./open.mjs";

const { functions, put, get, call } = open(process.argv[2]);
const two = (n) => 1n << BigInt(n);
const word = (x) => BigInt.asUintN(64, x);
const carry = (n) => (x, y, c) => { const s = x + y + c; return [s >> BigInt(n), s % two(n)]; };
// The numbers that each argument can be below, and the answer.
const want = {
  "Word.addByte": [[256n, 256n, 2n], carry(8)],
  "Word.flipByte": [[256n], (x) => 255n - x],
  "Word.addU64": [[two(64), two(64), 2n], carry(64)],
  "Word.flipU64": [[two(64)], (x) => word(~x)],
  "Word.add": [[two(64), two(64)], (x, y) => word(x + y)],
  "Word.sub": [[two(64), two(64)], (x, y) => word(x - y)],
  "Word.less": [[two(64), two(64)], (x, y) => (x < y ? 1n : 0n)],
  "Word.mulByte": [[two(64), two(64), 256n], (a, x, d) => word(a * 256n + x * d)],
  "Word.mul": [[two(64), two(64)], (x, y) => word(x * y)],
  "Decimal.ten": [[two(64)], (x) => [x / 10n, x % 10n]],
};
let state = 1n;
const random = (n) => { state = word(state * 6364136223846793005n + 1442695040888963407n); return ((state >> 11n) * (state >> 3n)) % n; };
let [calls, bad] = [0, 0];
for (const [name, [below, f]] of Object.entries(want)) {
  const { args, result } = functions[name];
  const ends = (n) => [0n, 1n, 2n, n / 2n - 1n, n / 2n, n - 2n, n - 1n].filter((x) => x >= 0n && x < n);
  let inputs = below.reduce((rows, n) => rows.flatMap((r) => ends(n).map((x) => [...r, x])), [[]]);
  for (let i = 0; i < 2000; i++) inputs.push(below.map((n) => random(random(2n) ? n : 1n + random(n))));
  for (const xs of inputs) {
    calls++;
    const got = get(result, call(name, ...xs.flatMap((x, i) => put(args[i], x))));
    const text = `${got.pair ?? got}`;
    if (text !== `${f(...xs)}` && ++bad < 5) console.log(`${name}(${xs}) is ${text} instead of ${f(...xs)}`);
  }
}
console.log(`${Object.keys(want).length} functions, ${calls} calls, ${bad} differ`);
process.exitCode = bad ? 1 : 0;
