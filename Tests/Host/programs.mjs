// The compiled random programs of Tests/Compiled.lean: programs.mjs DIRECTORY.
import fs from "node:fs";
import { open } from "./open.mjs";

const dir = process.argv[2];
// Numbers are written as text, and a value without words is not looked at.
const read = (types, t, v) =>
  v === null ? null : t.startsWith("num") ? BigInt(v) : t.startsWith("bytes") ? Buffer.from(v)
  : types[t].pair ? { pair: types[t].pair.map((u, i) => read(types, u, v[i])) }
  : { j: v[0], fields: types[t].makers[v[0]][1].filter((u) => u !== null).map((u, i) => read(types, u, v[1][i])) };
const same = (types, t, a, b) =>
  types[t].words === 0 || (t.startsWith("num") ? a === b : t.startsWith("bytes") ? a.equals(b)
  : types[t].pair ? types[t].pair.every((u, i) => same(types, u, a.pair[i], b.pair[i]))
  : a.j === b.j && types[t].makers[a.j][1].filter((u) => u !== null).every((u, i) => same(types, u, a.fields[i], b.fields[i])));
const text = (v) => JSON.stringify(v, (_, x) => (typeof x === "bigint" ? `${x}` : x));

let [programs, calls, bad] = [0, 0, 0];
for (const file of fs.readdirSync(dir).filter((f) => f.endsWith(".cases"))) {
  const base = `${dir}/${file.slice(0, -6)}`;
  const { functions, types, put, get, move, call } = open(base);
  programs++;
  for (const [name, inputs, output] of JSON.parse(fs.readFileSync(`${dir}/${file}`))) {
    const { args, result } = functions[name];
    calls++;
    let got;
    try {
      const words = call(name, ...args.flatMap((t, i) => put(t, read(types, t, inputs[i]))));
      // Read after a move, as the loop does between two rounds.
      got = get(result, move(result, words));
      if (same(types, result, got, read(types, result, output))) continue;
    } catch (e) { got = `${e}`; }
    if (++bad <= 5) console.log(`${base} ${name}(${text(inputs)}): ${text(got)} instead of ${text(output)}`);
  }
}
console.log(`${programs} programs, ${calls} calls, ${bad} differ`);
process.exitCode = bad ? 1 : 0;
