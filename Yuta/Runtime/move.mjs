// In open(), after capturing the initial top:
// const move = makeMove({ wasm, types, closures, start, dataStart });
// Input words are kept in JS. Nothing is written until all old reads finish.
const limit = 2 ** 32;
function check(ok, why) {
  if (!ok) throw new RangeError(why);
}
function address(x) {
  const p = Number(x);
  check(Number.isSafeInteger(p) && p >= 0 && p <= limit, "invalid address");
  return p;
}

// A grow can replace the buffer, even when initiated by the program.
export function memoryView(wasm) {
  let current;
  return () => {
    const buffer = wasm.memory.buffer;
    if (current?.buffer !== buffer) current = new DataView(buffer);
    return current;
  };
}

export function ensureCapacity(memory, end) {
  const more = end - memory.buffer.byteLength;
  if (more > 0) {
    try {
      memory.grow(Math.ceil(more / 65536));
    } catch (e) {
      if (e instanceof RangeError)
        throw new WebAssembly.RuntimeError(`linear memory exhausted in host (need ${end} bytes)`);
      throw e;
    }
  }
}

export function makeMove({wasm, types, closures, start = wasm.top.value,
                          dataStart = wasm.dataStart.value, view = memoryView(wasm)}) {
  const base = address(start), boundary = address(dataStart);
  check(boundary > 0 && boundary <= base && base % 8 === 0, "invalid start");
  function width(t) {
    const n = types[t]?.words;
    check(Number.isSafeInteger(n) && n >= 0, "missing layout " + t);
    return n;
  }

  // An erased index and a zero-word value occupy no physical field.
  const fieldWidth = t => t === null ? 0 : width(t);

  // Compare in storage order, validating the entire incoming row even on mismatch.
  function sameFields(cached, incoming) {
    let i = 0, same = true;
    for (const t of incoming) {
      if (!fieldWidth(t)) continue;
      while (i < cached.length && !fieldWidth(cached[i])) i++;
      if (cached[i++] !== t) same = false;
    }
    while (i < cached.length && !fieldWidth(cached[i])) i++;
    return same && i === cached.length;
  }

  return function move(type, words, stats) {
    const old = view();
    const top = address(wasm.top.value);
    check(base <= top && top <= old.byteLength, "invalid top");
    check(words.length === width(type), "root width");
    const roots = Array.from(words, x => BigInt.asUintN(64, x));
    const cells = new Map(), slices = [], todo = [], out = [];
    let reads = 0, steps = 0;
    function row(ts, src, i, dst, j) {
      for (const t of ts) {
        const n = fieldWidth(t);
        if (!n) continue;
        todo.push({t, src, i, dst, j});
        i += n;
        j += n;
      }
      return i;
    }
    // A cache hit returns the forwarded pointer without reading the children.
    // Constructors compare the actual row, closures use the global capture table.
    function visit(p, kind, makers) {
      check(p >= base && p % 8 === 0 && p + 8 <= top, "cell outside heap");
      const cached = cells.get(p);
      if (cached) {
        check(cached.kind === kind, "conflicting cell layout");
        if (kind === "data" && cached.makers !== makers) {
          const ts = makers[cached.tag]?.[1];
          check(Array.isArray(ts), "conflicting cell layout");
          check(sameFields(cached.ts, ts), "conflicting cell layout");
        }
        return cached.pointer;
      }
      const first = old.getBigUint64(p,true);
      const tag = Number(first);
      const ts = kind === "bytes" ? [] :
        kind === "data" ? makers[tag]?.[1] : closures[tag];
      check(Array.isArray(ts), "unknown constructor or closure");
      // A row starts after its tag. Queue its fields and measure the cell
      // in the same pass. The worklist only reads src after visit returns.
      const j = out.length, src = [first];
      const n = kind === "bytes" ? 3 : row(ts,src,1,out,j+1);
      check(p + 8*n <= top, "cell outside heap");
      check(base + 8*(j+n) <= limit, "heap overflow");
      const pointer = BigInt(base + 8*j);
      cells.set(p,{pointer,kind,tag,ts,makers});
      for (let i=1; i<n; i++) src.push(old.getBigUint64(p+8*i,true));
      reads += n;
      out.length += n;
      out[j] = first;
      if (kind === "bytes") todo.push({t:null,src,i:1,dst:out,j:j+1});
      return pointer;
    }

    const result = new Array(words.length);
    row([type],roots,0,result,0);
    while (todo.length) {
      const {t,src,i,dst,j} = todo.pop();
      steps++;
      const ty = t === null ? {} : types[t];
      if (ty.opt || ty.pair || ty.record) {
        const ts = ty.opt ? [ty.opt] : ty.pair ?? ty.makers[0][1];
        check(row(ts,src,i,dst,j) === i + width(t), "invalid inline width");
      } else if (t === null || t.startsWith("bytes")) {
        const a = address(src[i]), e = address(src[i+1]);
        if (e === 0) {
          dst[j] = a === 0 ? 0n : visit(a,"bytes");
          dst[j+1] = 0n;
        } else {
          check(base <= a && a <= e && e <= top, "slice outside heap");
          slices.push({a,e,dst,j});
        }
      } else if (t.startsWith("num") || src[i] < boundary) {
        dst[j] = src[i];
      } else {
        dst[j] = visit(address(src[i]),ty.makers ? "data" : "closure",ty.makers);
      }
    }

    // JOIN also supports slices with distinct ends. Use one allocation per
    // connected interval, including touching endpoints and empty suffixes.
    slices.sort((x,y) => x.a-y.a);
    let end = base + 8*out.length;
    const arrays = [];
    for (let i=0; i<slices.length;) {
      const first = slices[i].a;
      let last = first;
      do {
        const {a,e,dst,j} = slices[i++];
        last = Math.max(last,e);
        dst[j] = BigInt(end+a-first);
        dst[j+1] = BigInt(end+e-first);
      } while (i<slices.length && slices[i].a <= last);
      arrays.push({p:end, bytes:new Uint8Array(old.buffer,first,last-first).slice()});
      end += 8*(Math.floor((last-first)/8)+1);
      check(end <= limit, "heap overflow");
    }

    ensureCapacity(wasm.memory, end);
    wasm.reset();
    const dest = view();
    for (let i=0;i<out.length;i++) dest.setBigUint64(base+8*i,out[i],true);
    const heap = new Uint8Array(dest.buffer);
    for (const {p,bytes} of arrays) heap.set(bytes,p);
    wasm.top.value = BigInt(end);
    if (stats) Object.assign(stats,{reads,steps,cells:cells.size,writes:out.length,
                                    arrays:arrays.length,bytes:end-base});
    return result;
  };
}
