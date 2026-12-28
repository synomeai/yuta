// worker.mjs DIR: call the modules of Tests/worker.py as Workers does.
import assert from "node:assert/strict";
import fs from "node:fs";

const dir = process.argv[2];
globalThis.compiled = {};
async function load(name) {
  const text = fs.readFileSync(`${dir}/${name}.mjs`, "utf8");
  const line = `import code from "./${name}.wasm";\n`;
  assert(text.startsWith(line) && !text.includes("node:"));
  compiled[name] = new WebAssembly.Module(fs.readFileSync(`${dir}/${name}.wasm`));
  return import("data:text/javascript," + encodeURIComponent(`const code = globalThis.compiled.${name}, Buffer = undefined, process = undefined;\n` + text.slice(line.length)));
}
const [wc, grep, copy, flip, upgrade] = await Promise.all(["wc", "grep", "copy", "flip", "upgrade"].map(load));

async function ask(worker, body, arg = "") {
  const url = "https://example.com/?arg=" + encodeURIComponent(arg);
  const r = await worker.default.fetch(new Request(url, body === undefined ? {} : { method: "POST", body, duplex: "half" }));
  return [r.status, r.headers.get("yuta-exit"), await r.text()];
}
// Each entry of a Worker is a handler or a function.
assert.deepEqual(Object.keys(wc), ["default", "run"]);
assert.deepEqual(Object.keys(flip), ["call", "default"]);

assert.deepEqual(await ask(wc, undefined), [200, "0", "0 0 0\n"]);
assert.deepEqual(await ask(wc, "one two\n"), [200, "0", "1 2 8\n"]);
const pieces = (xs) => new ReadableStream({ start(c) { for (const x of xs) c.enqueue(new TextEncoder().encode(x)); c.close(); } });
assert.deepEqual(await ask(grep, pieces(["a", "", "b\nc", "d\nx証", "明"]), "証明"), [200, "0", "x証明\n"]);
assert.deepEqual(await ask(grep, "ab\n", "zz"), [200, "1", ""]);
const text = "one two\n".repeat(200000);
assert.deepEqual(await ask(copy, text), [200, "0", text]);

// The tool sees the failure of its input, as it does for a file.
const failing = new ReadableStream({ start(c) { c.enqueue(new Uint8Array([97])); }, pull(c) { c.error(new Error("lost")); } });
assert.equal((await copy.run("", failing)).code, 1);

// Requests do not share a memory.
const sizes = Array.from({ length: 30 }, (_, i) => i * 1000);
assert.deepEqual(await Promise.all(sizes.map((n) => ask(wc, "a b\n".repeat(n)))),
  sizes.map((n) => [200, "0", `${n} ${2 * n} ${4 * n}\n`]));

assert.equal(flip.call("5"), "250");
assert.deepEqual(await ask(flip, "5\n\n0\n"), [200, null, "250\n255\n"]);
assert.deepEqual(await ask(flip, "5\n256\n"), [400, null, "expected a number from 0 to 255\n"]);
assert.deepEqual(await ask(flip, "1\t2\n"), [400, null, "Word.flipByte takes 1 inputs, but 2 were given\n"]);
assert.deepEqual(await ask(upgrade, "Cons(V1, Cons(Data, Nil))\n"), [200, null, "Ok(Cons(V2, Cons(Data, Nil)))\n"]);
assert.equal((await ask(upgrade, "Cons(V1, ".repeat(200000)))[0], 500);
