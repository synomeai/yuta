// The two files of yuta-wasm, with the same runtime as yuta build.
import * as memory from "../../Yuta/Runtime/move.mjs";
import fs from "node:fs";
import { instantiate } from "../../Yuta/Runtime/values.mjs";

// The tests compare bytes as a Buffer.
const buffers = (v) => v instanceof Uint8Array ? Buffer.from(v.buffer, v.byteOffset, v.length)
  : v?.pair ? { pair: v.pair.map(buffers) }
  : v?.fields ? { ...v, fields: v.fields.map(buffers) } : v;

export function open(base) {
  const code = new WebAssembly.Module(fs.readFileSync(base + ".wasm"));
  const machine = instantiate(code, JSON.parse(fs.readFileSync(base + ".json")), memory);
  return { ...machine, get: (type, words) => buffers(machine.get(type, words)) };
}
