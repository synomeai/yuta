// A value at a known type. No expressions, names of functions or evaluation.
function constructorFields(makers, j) {
  const row = makers[j][1];
  return row.includes(null) ? row.filter(t => t !== null) : row;
}

function read(types, type, source) {
  const tokens = source.match(/[^\s(),]+|[(),]/gu) ?? [];
  let pos = 0;
  function take(token) {
    if (tokens[pos++] !== token) throw new Error(`expected ${token}`);
  }
  function number(below) {
    const word = tokens[pos++];
    const n = /^(0|[1-9][0-9]*)$/.test(word) ? BigInt(word) : null;
    const limit = BigInt(below);
    if (n === null || n >= limit) throw new Error(`expected a number from 0 to ${limit - 1n}`);
    return n;
  }
  function fields(row) {
    if (!row.length) return [];
    take("(");
    const values = row.map((t, i) => {
      if (i) take(",");
      return value(t);
    });
    take(")");
    return values;
  }
  function value(t) {
    const { below, pair, bytes, makers } = types[t];
    if (below) return number(below);
    if (pair) return { pair: fields(pair) };
    if (bytes) {
      const data = [];
      while (tokens[pos] === bytes[1]) {
        pos++;
        take("(");
        data.push(Number(number(256)));
        take(",");
      }
      take(bytes[0]);
      for (let i = 0; i < data.length; i++) take(")");
      return Uint8Array.from(data);
    }
    const maker = tokens[pos++];
    const j = makers.findIndex(row => row[0] === maker);
    if (j < 0) throw new Error(`expected a constructor of ${t.split(/[#\[]/)[0]}`);
    return { maker, j, fields: fields(constructorFields(makers, j)) };
  }
  const result = value(type);
  if (pos !== tokens.length) throw new Error(`unexpected ${tokens[pos]}`);
  return result;
}

function show(types, t, value) {
  const { below, pair, bytes, makers } = types[t];
  if (below) return String(value);
  if (bytes) {
    const parts = Array.from(value, n => `${bytes[1]}(${n}, `);
    return parts.join("") + bytes[0] + ")".repeat(parts.length);
  }
  const row = pair ?? constructorFields(makers, value.j);
  const fields = (pair ? value.pair : value.fields).map((x, i) => show(types, row[i], x));
  return (pair ? "" : value.maker) + (fields.length ? `(${fields.join(", ")})` : "");
}

// One call of the only function, from the text of its inputs to the text of the
// answer. `Refused` is an input that does not fit, before anything ran.
export class Refused extends Error {}
export function caller({ functions, types, wasm, put, call, get }) {
  const [[name, { args, result }]] = Object.entries(functions);
  return function one(xs) {
    if (args.length !== xs.length)
      throw new Refused(`${name} takes ${args.length} inputs, but ${xs.length} were given`);
    const values = args.map((t, i) => {
      try { return read(types, t, xs[i]); }
      catch (e) { throw e instanceof RangeError ? e : new Refused(e.message); }
    });
    try {
      const words = args.flatMap((t, i) => put(t, values[i]));
      return show(types, result, get(result, call(name, ...words)));
    } finally {
      // A new call has no live arguments or results from the preceding one.
      wasm.reset();
    }
  };
}

// In batch mode a blank line makes no call. Keep empty fields between tabs.
// Deliver each answer immediately so the command can stream its output.
export function forEachCall(one, text, write) {
  for (let start = 0; start < text.length;) {
    const newline = text.indexOf("\n", start);
    const end = newline < 0 ? text.length : newline;
    if (end > start) write(one(text.slice(start, end).split("\t")));
    start = end + 1;
  }
}
