// Values of a program as WebAssembly, from outside. A value is `{maker, j, fields}`
// for a constructor and its place in the declaration, `{pair}`, a BigInt, a
// Uint8Array for bytes, and null for what has no words, or for a function: only `move` looks
// into a function. The types are in BASE.json.
export function instantiate(module, { functions, types, closures }, { ensureCapacity, makeMove }) {
  const { exports: wasm } = new WebAssembly.Instance(module);
  const dataStart = Number(wasm.dataStart.value);
  const start = Number(wasm.top.value);
  const move = makeMove({ wasm, types, closures, start, dataStart });
  const view = () => new DataView(wasm.memory.buffer);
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

  function getBytes([a, e]) {
    // Cells first, then at most one row.
    const cells = [];
    const v = view();
    while (a !== e && e === 0n) {
      cells.push(v.getUint8(Number(a)));
      [a, e] = [v.getBigUint64(Number(a) + 8, true), v.getBigUint64(Number(a) + 16, true)];
    }
    const row = new Uint8Array(wasm.memory.buffer, Number(a), Number(e - a));
    const out = new Uint8Array(cells.length + row.length);
    out.set(cells);
    out.set(row, cells.length);
    return out;
  }

  function put(type, value) {
    if (type.startsWith("bytes")) return putBytes(value);
    if (type.startsWith("num")) return [BigInt(value)];
    const { record, makers, pair, words: size } = types[type];
    if (pair) return pair.flatMap((t, i) => put(t, value.pair[i]));
    if (size === 0) return [];
    if (!makers) throw new Error("only a program can make this value");
    const j = value.j ?? makers.findIndex(([name]) => name === value.maker);
    let i = 0;
    const words = makers[j][1].flatMap((t) => (t === null ? [] : put(t, value.fields[i++])));
    if (record) return words;
    if (words.length === 0) return [BigInt(j)];
    return [cell([BigInt(j), ...words])];
  }

  function get(type, words) {
    if (type.startsWith("bytes")) return getBytes(words);
    if (type.startsWith("num")) return BigInt.asUintN(64, words[0]);
    const { record, makers, pair } = types[type];
    if (!pair && !makers) return null;
    if (pair) {
      const n = types[pair[0]].words;
      return { pair: [get(pair[0], words.slice(0, n)), get(pair[1], words.slice(n))] };
    }
    const small = !record && words[0] < dataStart;
    const j = record ? 0 : Number(small ? words[0] : load(words[0], 0));
    const [maker, row] = makers[j];
    const fields = [];
    let i = 0;
    for (const t of row) {
      if (t === null) continue;
      const n = types[t].words;
      fields.push(get(t, Array.from({ length: n }, (_, k) => (record ? words[i + k] : load(words[0], 1 + i + k)))));
      i += n;
    }
    return { maker, j, fields };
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
