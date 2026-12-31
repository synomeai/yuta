// Values of a program as WebAssembly, from outside. A value is `{maker, j, fields}`
// for a constructor and its place in the declaration, `{pair}`, a BigInt, a
// Uint8Array for bytes, and null for what has no words, or for a function: only `move` looks
// into a function. The types are in BASE.json.

export function instantiate(module, { functions, types, closures }, { ensureCapacity, makeMove, memoryView }) {
  const { exports: wasm } = new WebAssembly.Instance(module);
  const dataStart = Number(wasm.dataStart.value);
  const start = Number(wasm.top.value);
  const view = memoryView(wasm);
  const move = makeMove({ wasm, types, closures, start, dataStart, view });
  const load = (p, i) => view().getBigUint64(Number(p) + 8 * i, true);

  // The next free place: a multiple of 8. The memory ends at `end` then.
  function room(size) {
    const at = Number(wasm.top.value);
    const end = Math.ceil((at + size) / 8) * 8;
    ensureCapacity(wasm.memory, end);
    wasm.top.value = BigInt(end);
    return at;
  }

  function cell(words) {
    const at = room(8 * words.length);
    const v = view();
    words.forEach((w, k) => v.setBigUint64(at + 8 * k, w, true));
    return BigInt(at);
  }

  // Bytes in a row are the list from the first word to the second one.
  function putBytes(data) {
    const at = room(data.length + 1);
    new Uint8Array(wasm.memory.buffer).set(data, at);
    return [BigInt(at), BigInt(at + data.length)];
  }

  function getBytes(a, e) {
    // Cells first, then at most one row.
    const cells = [];
    const v = view();
    while (a !== e && e === 0n) {
      cells.push(v.getUint8(Number(a)));
      [a, e] = [v.getBigUint64(Number(a) + 8, true), v.getBigUint64(Number(a) + 16, true)];
    }
    const row = new Uint8Array(v.buffer, Number(a), Number(e - a));
    const out = new Uint8Array(cells.length + row.length);
    out.set(cells);
    out.set(row, cells.length);
    return out;
  }

  // Inline fields append directly to their parent's row. Only a tagged
  // constructor needs a separate row, and its tag alone is immediate.
  function append(type, value, words) {
    if (type.startsWith("bytes")) return words.push(...putBytes(value));
    if (type.startsWith("num")) return words.push(BigInt(value));
    const { record, makers, pair, words: size } = types[type];
    if (size === 0) return;
    if (!pair && !makers) throw new Error("only a program can make this value");
    const j = pair ? 0 : value.j ?? makers.findIndex(([name]) => name === value.maker);
    const fields = pair ? value.pair : value.fields;
    const layout = pair ?? makers[j][1];
    const inline = pair || record;
    const row = inline ? words : [BigInt(j)];
    let i = 0;
    for (const t of layout) {
      if (t !== null) append(t, fields[i++], row);
    }
    if (!inline) words.push(row.length === 1 ? row[0] : cell(row));
  }

  function put(type, value) {
    const words = [];
    append(type, value, words);
    return words;
  }

  function get(type, words, at = 0, end = words.length) {
    // Each nested field is confined to its declared part of the row.
    if (type.startsWith("bytes")) {
      if (at + 2 > end) throw new TypeError("field exceeds its row");
      return getBytes(words[at], words[at + 1]);
    }
    if (type.startsWith("num")) {
      if (at >= end) throw new TypeError("field exceeds its row");
      return BigInt.asUintN(64, words[at]);
    }
    const { record, makers, pair } = types[type];
    if (!pair && !makers) return null;
    // Inline fields share the input row. A tagged cell starts a new row in memory.
    const inline = pair || record;
    if (!inline && at >= end) throw new TypeError("missing constructor tag");
    const j = inline ? 0 : Number(words[at] < dataStart ? words[at] : load(words[at], 0));
    const row = pair ?? makers[j][1];
    const fields = [];
    let i = inline ? at : 1;
    for (const t of row) {
      if (t === null) continue;
      const n = types[t].words;
      fields.push(inline ? get(t, words, i, Math.min(end, i + n))
        : get(t, Array.from({ length: n }, (_, k) => load(words[at], i + k))));
      i += n;
    }
    return pair ? { pair: fields } : { maker: makers[j][0], j, fields };
  }

  function call(name, ...words) {
    try {
      const r = wasm[name](...words);
      return r === undefined ? [] : Array.isArray(r) ? r : [r];
    } catch (e) {
      if (e instanceof WebAssembly.RuntimeError && wasm.top.value > wasm.memory.buffer.byteLength)
        throw new WebAssembly.RuntimeError(`linear memory exhausted in ${name} (need ${wasm.top.value} bytes)`);
      throw e;
    }
  }
  return { functions, types, wasm, putBytes, put, get, move, call };
}

// Why there was no answer, for the user of the program.
export function reason(e) {
  return e instanceof WebAssembly.RuntimeError && e.message.startsWith("linear memory exhausted in ")
    ? "linear memory exhausted"
    : e instanceof RangeError && /call stack/i.test(e.message)
    ? "the input is too deep for the stack" : e.message;
}
