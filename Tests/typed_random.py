"""python3 Tests/typed_random.py [SEED [COUNT]] [--start N] [--show]
Use COUNT=1 --start N --show to inspect one case. An increase, wrong answer,
refusal, failed generation or batch failure returns 1 after printing totals.
Requires lake build yuta yuta-wasm and Node 22+. If ../JOIN is built, also
compare translation and allocation with its yuta-wasm. Defaults to 101 100.
Each generated Spec is independent. Batch.test amortizes parsing and certify.
"""
import argparse
from collections import Counter
import ctypes
from dataclasses import dataclass
import json
import os
from pathlib import Path
import random
import subprocess as sp
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
OLD = ROOT.parent / "JOIN/.lake/build/bin"
WORD = ["Examples/Word/Word.yuta", "Examples/Word/Bytes.yuta"]
KINDS = "tree mutual share closure width rebuild scan generic deep reuse".split()
MAX = 2**64 - 1
EDGES = [0, 1, 254, 255, 256, 257, 2**32-1, 2**32, 2**32+1, MAX-1, MAX]


@dataclass
class Case:
    index: int
    kind: str
    source: str
    row: list
    x: int
    oracle: object = None

    def line(self, i):
        value = "".join(f"More({v}," for v in self.row) + "End" + ")"*len(self.row)
        return f"I{i}\t{value}\t{self.x}\n"


def spec_module(name, body, imports=()):
    uses = " ".join(f"use {mod};" for mod in ("Word", "Bytes", *imports))
    return f"Spec {name} {{ {uses}\n{body}}}\n"


def generate(seed, index):
    r = random.Random(f"{seed}/{index}")
    pick = r.choice
    kind = KINDS[index % len(KINDS)]
    x = pick(EDGES + [r.getrandbits(64)])
    k = pick(EDGES + [r.getrandbits(64)])
    b = pick([0, 1, 254, 255, r.randrange(256)])
    op = pick(["add", "sub"])
    row = [r.randrange(256) for _ in range(pick([0, 1, 2, 5, 8]))]
    def arithmetic(u,v):
        return (u+v if op=="add" else u-v) & MAX

    defs = ""
    if kind in ("tree", "share", "closure"):
        # Generate a tree expression and vary traversal order independently.
        def tree(depth):
            if not depth or r.randrange(4) == 0:
                return pick(["x", str(k), str(r.randrange(256))])
            return tree(depth-1),tree(depth-1)

        def show(node):
            if isinstance(node,str):
                return f"Leaf({node})"
            return f"Fork({show(node[0])},{show(node[1])})"

        left, right = pick([("l", "r"), ("r", "l")])
        defs = f"""
  {'type' if kind == 'tree' else 'data'} T {{ Leaf(U64); Fork(T,T); }}
  fn change(t: T): T {{ match t {{
    Leaf(y) => Leaf({op}(y,{k})); Fork(l,r) => Fork(change({left}),change({right})); }} }}
"""
        if kind == "tree":
            defs += """
  type Out { Out(U64); }
  fn read(t: T): Out { match t { Leaf(y) => Out(y);
    Fork(l,r) => match read(l) { Out(u) => match read(r) { Out(v) => Out(sub(u,v)); }; }; } }
"""
        else:
            defs += """
  fn read(t: T): U64 { match t { Leaf(y) => y; Fork(l,r) => sub(read(l),read(r)); } }
"""
        root = tree(2),tree(1)
        t = show(root)
        def oracle(a,x):
            def read(node,n):
                if isinstance(node,str):
                    return (x if node=="x" else int(node)) + n*arithmetic(0,k)
                l,r = node[::-1] if left=="r" and n%2 else node
                return read(l,n)-read(r,n)
            if kind=="tree":
                return read(root,changes)
            old,new = read(root,0),read(root,1)
            if kind=="share":
                return arithmetic(new-old,old)
            def f(y):
                return y-old-a[0] if index%20==3 and a else arithmetic(new,y)
            return arithmetic(f(x)+f(b),old)

        if kind == "tree":
            changes = r.randint(1, 3)
            for _ in range(changes):
                t = f"change({t})"
            expr = f"match read({t}) {{ Out(y) => y; }}"
        elif kind == "share":
            defs += """
  data Both { Both(T,T); }
  fn split(p: Both): U64 { match p { Both(l,r) => sub(read(change(l)),read(r)); } }
"""
            expr = f"let t = {t}; {op}(split(Both(t,t)),read(t))"
        else:
            defs += f"""
  fn hold(t: T): U64 -> U64 {{ fn(y) {{ {op}(read(change(t)),y) }} }}
  fn call(f: U64 -> U64, y: U64): U64 {{ add(f(y),f({b})) }}
"""
            if index % 20 == 3:
                expr = f"""let t = {t};
    let f: U64 -> U64 = match a {{ End => hold(t); More(v,q) =>
      fn(z) {{ sub(z,add(read(t),U64(0,0,0,0,0,0,0,v))) }}; }};
    {op}(call(f,x),read(t))"""
            else:
                expr = f"let t = {t}; {op}(call(hold(t),x),read(t))"
    elif kind == "mutual":
        defs = f"""
  data A {{ Stop; Wrap(Bs); }}
  data Bs {{ Done; Pair(U64,A); }}
  fn visit(t: A): A {{ match t {{ Stop => Stop; Wrap(u) => Wrap(pass(u)); }} }}
  fn pass(u: Bs): Bs {{ match u {{ Done => Done; Pair(y,t) => Pair({op}(y,{k}),visit(t)); }} }}
  fn read(t: A): U64 {{ match t {{ Stop => 0; Wrap(u) => readB(u); }} }}
  fn readB(u: Bs): U64 {{ match u {{ Done => 1; Pair(y,v) => let z = read(v); sub(y,z); }} }}
"""
        t = pick(["Stop", "Wrap(Done)"])
        end = int(t!="Stop")
        fields = [pick(["x",str(b)]) for _ in range(r.randint(2,5))]
        for field in fields:
            t = f"Wrap(Pair({field},{t}))"
        def oracle(a,x):
            acc = end
            for field in fields:
                acc = arithmetic(arithmetic(x if field=="x" else b,k),k)-acc
            return acc
        expr = f"read(visit(visit({t})))"
    elif kind == "width":
        digits = [f"d{i}" for i in range(8)]
        args = [pick(digits + ["s", "s", str(b)]) for _ in digits]
        args[r.randrange(8)] = "s"
        digit,carry = pick(digits),r.randrange(2)
        def oracle(a,x):
            z = arithmetic(x,k)
            env = dict(zip(digits,z.to_bytes(8,"big")))
            total = env[digit]+b+carry
            env["s"] = total%256
            y = int.from_bytes(bytes(env.get(d,b) for d in args),"big")
            return y+z if total>=256 else y-x
        expr = f"""let z = {op}(x,{k});
    match z {{ U64({','.join(digits)}) =>
      let (c,s) = addByte({digit},{b},{carry});
      let y = U64({','.join(args)});
      match c {{ 0 => sub(y,x); 1 => add(y,z); }}; }}"""
    elif kind == "rebuild":
        byte = pick(["y","flipByte(y)"])
        def oracle(a,x):
            if not a:
                return x
            copy = a if byte=="y" else [255-y for y in a]
            parts = {"cat(t,copy(a))":a[1:]+copy, "cat(copy(t),a)":copy[1:]+a,
                     "cat(copy(a),t)":copy+a[1:]}
            for y in [b]+parts[pair]:
                x = arithmetic(~x,y)
            return x
        defs = f"""
  fn copy(a: Bytes): Bytes {{ match a {{ End => End; More(y,t) => More({byte},copy(t)); }} }}
  fn fold(a: Bytes, s: U64): U64 {{ match a {{ End => s;
    More(y,t) => fold(t,{op}(flipU64(s),U64(0,0,0,0,0,0,0,y))); }} }}
"""
        pair = pick(["cat(t,copy(a))", "cat(copy(t),a)", "cat(copy(a),t)"])
        expr = f"match a {{ End => x; More(y,t) => fold(More({b},{pair}),x); }}"
    elif kind == "scan":
        # Packed host input, with hits on either side of a 16-byte boundary.
        stop = pick([0, 1, 2])
        row = [r.randrange(43, 256) for _ in range(pick([0, 8, 16, 17, 33]))]
        at = pick([0, 7, 15, 16, len(row), None])
        if at is not None:
            row.insert(at, stop)
        defs = f"""
  fn hit(y: Byte): Bit {{ match y {{ {stop} => 1; _ => 0; }} }}
  fn seek(a: Bytes, s: U64): U64 {{ match a {{ End => s; More(y,t) =>
    match hit(y) {{ 1 => {op}(s,{k}); 0 => seek(t,add(s,1)); }}; }} }}
"""
        expr = "seek(a,x)"
        def oracle(a,x):
            return arithmetic(x+a.index(stop),k) if stop in a else x+len(a)
        if r.randrange(3) == 0:
            # Vary the byte selected from a wide argument (including high bits).
            digit = r.randrange(8)
            def oracle(a,x):
                return x if x.to_bytes(8,"big")[digit] in a else k
            target = (x >> (8*(7-digit))) & 255
            row = [target if y == stop else y for y in row]
            defs = f"""
  fn zero(v: Byte): Bit {{ match v {{ 0 => 1; _ => 0; }} }}
  fn seek(a: Bytes, z: U64): U64 {{ match a {{ End => {k}; More(y,t) =>
    match z {{ U64(d0,d1,d2,d3,d4,d5,d6,d7) =>
      let (c,s) = addByte(y,flipByte(d{digit}),1);
      match zero(s) {{ 1 => z; 0 => seek(t,z); }}; }}; }} }}
"""
    elif kind == "generic":
        defs = """
  data Box[A] { Box(A); }
  fn get[A](p: Box[A]): A { match p { Box(y) => y; } }
  fn keep(index u: U64, once v: U64): U64 { v }
"""
        def oracle(a,x):
            return arithmetic(x,k)+b
        expr = f"""let p: Box[Byte] = Box({b}); let q: Box[U64] = Box({op}(x,{k}));
    keep(x,add(get(q),U64(0,0,0,0,0,0,0,get(p))))"""
        if r.randrange(2):
            def oracle(a,x):
                return arithmetic(x,k)-(a[0] if a else 0)
            expr = f"""let u: Box[Bytes] = Box(a); let v: Box[U64] = Box({op}(x,{k}));
    match get(u) {{ End => get(v); More(y,t) =>
      keep(x,sub(get(v),U64(0,0,0,0,0,0,0,y))); }}"""
    elif kind == "deep":
        defs = """
  data N { 0; S(N) = 1; }
  fn twice(n: N): N { match n { 0 => 0; S(m) => S(S(twice(m))); } }
  fn back(n: N, z: Bit): Bit { match n { 0 => z; S(m) => flipBit(back(m,z)); } }
"""
        n = str(r.randint(4, 9))
        for _ in range(r.randint(6, 9)):
            n = f"twice({n})"
        if r.randrange(2):
            n = f"S({n})"
        bit = r.randrange(2)
        def oracle(a,x):
            return k if bit ^ n.startswith("S") else x
        expr = f"match back({n},{bit}) {{ 0 => x; 1 => {k}; }}"
    else:
        defs = f"""
  type Cell {{ Empty; Full(U64); }}
  fn loop(a: Bytes, c: Cell): Cell {{ match a {{ End => c; More(y,t) =>
    match c {{ Empty => loop(t,Full({k})); Full(z) => loop(t,Full({op}(z,U64(0,0,0,0,0,0,0,y)))); }}; }} }}
"""
        initial = pick(["Empty","Full(x)"])
        def oracle(a,x):
            if initial=="Empty" and a:
                x,a = k,a[1:]
            for y in a:
                x = arithmetic(x,y)
            return x
        expr = f"match loop(a,{initial}) {{ Empty => x; Full(z) => z; }}"
    source = spec_module(f"C{index}", f"{defs}  fn go(a: Bytes, x: U64): U64 {{ {expr} }}\n")
    return Case(index, kind, source, row, x, oracle)


def program(cases):
    imports = [f"C{c.index}" for c in cases]
    tags = " ".join(f"I{i};" for i in range(len(cases)+1))
    arms = " ".join(f"I{i} => C{c.index}.go(a,x);" for i,c in enumerate(cases))
    return "".join(c.source for c in cases) + spec_module("Batch", f"""  data Tag {{ {tags} }}
  fn test(i: Tag, a: Bytes, x: U64): U64 {{ match i {{ {arms} _ => x; }} }}
""", imports)


NODE = """
const fs = require('fs');
const mod = new WebAssembly.Module(fs.readFileSync(process.argv[1]));
for (const [i,bs,...words] of JSON.parse(fs.readFileSync(0,'utf8'))) {
  const w = new WebAssembly.Instance(mod).exports;
  const p = w.top.value, q = p + BigInt(bs.length);
  new Uint8Array(w.memory.buffer).set(bs, Number(p));
  w.top.value = q;
  try {
    const args = [p, q, ...words.map(BigInt)];
    if (!process.argv[2]) args.unshift(BigInt(i));
    const v = w[process.argv[2] || 'Batch.test'](...args);
    console.log(JSON.stringify([String(BigInt.asUintN(64,v)), Number(w.top.value-q)]));
  } catch(e) { console.log(JSON.stringify([String(e),null])); }
}
"""


def rss(pid):
    if sys.platform == "darwin":
        info = (ctypes.c_uint64 * 128)()
        if LIB.proc_pidinfo(pid, 4, 0, info, ctypes.sizeof(info)) > 0:
            return info[1]
    else:
        try:
            return int(Path(f"/proc/{pid}/statm").read_text().split()[1]) * os.sysconf("SC_PAGE_SIZE")
        except FileNotFoundError:
            pass
    return 0


if sys.platform == "darwin":
    LIB = ctypes.CDLL("/usr/lib/libproc.dylib")


def run(cmd, stdin="", allow_failure=False):
    # communicate with a timeout can be resumed without losing stdout.
    deadline = min(DEADLINE, time.monotonic() + 40)
    with sp.Popen(cmd, cwd=ROOT, stdin=sp.PIPE, stdout=sp.PIPE, stderr=sp.PIPE,
                  text=True, start_new_session=True) as p:
        try:
            while True:
                try:
                    out, err = p.communicate(stdin, timeout=.1)
                    break
                except sp.TimeoutExpired:
                    stdin = None
                    if time.monotonic() > deadline or rss(p.pid) > 2**31:
                        reason = "time" if time.monotonic() > deadline else "memory"
                        raise RuntimeError(f"{reason} limit: {cmd[0]}")
        finally:
            if p.poll() is None:
                os.killpg(p.pid, 9)
        if p.returncode and not (allow_failure and p.returncode == 1):
            raise RuntimeError(f"{cmd[0]} exited {p.returncode}: {err} {out}")
        return p.returncode, out, err


def probe(tmp):
    # Reuse Lake's exact dependency objects, replacing only the CLI main.
    rsp = (BIN / "yuta-wasm.rsp").read_text().splitlines()
    deps = [line for line in rsp if "Tests/Host/Wasm.c.o" not in line]
    if len(rsp) != len(deps)+1:
        raise RuntimeError("unexpected yuta-wasm.rsp; rebuild yuta-wasm")
    (tmp / "deps.rsp").write_text("\n".join(deps)+"\n")
    run(["lean", "-c", tmp/"rows.c", "Tests/TypedRows.lean"])
    run(["leanc", "-o", tmp/"rows", tmp/"rows.c", "@"+str(tmp/"deps.rsp")])


def check(tmp, cases, stats):
    src = tmp/"Cases.yuta"
    src.write_text(program(cases))
    files = [*WORD, src, "--", "Batch.test"]
    exports = files + [f"C{c.index}.change" for c in cases if c.kind == "tree"]
    inputs = "".join(c.line(i) for i,c in enumerate(cases))
    status, out, err = run([BIN/"yuta", "run", *files, "-"], inputs, True)
    results = {}
    for label, folder in [("new", BIN), ("old", OLD)]:
        if label == "old" and not (folder/"yuta-wasm").is_file():
            continue
        results[label] = run([folder/"yuta-wasm", tmp/label, *exports], allow_failure=True)
    new = results["new"][0]
    old = results["old"][0] if "old" in results else None
    if (status or new or old) and len(cases) > 1:
        print("split", cases[0].index, len(cases), status, new, old,
              err, results["new"][2], results["old"][2] if old else "", flush=True)
        stats["split"] += 1
        mid = len(cases)//2
        for half in (cases[:mid], cases[mid:]):
            check(tmp, half, stats)
        return

    def record(issue, case, *detail):
        stats[issue] += 1
        print(issue, case.index, case.kind, *detail, flush=True)

    stats["generated"] += len(cases)
    if status and new:
        # yuta-wasm explicitly certifies before translation. Disambiguate
        # interpreter runtime errors from source errors with yuta's check mode.
        if run([BIN/"yuta", *WORD, src], allow_failure=True)[0]:
            record("invalid", cases[0], err, out)
            return
    stats["certified"] += len(cases)
    if status:
        raise RuntimeError(f"interpreter failure: {err} {out}")
    if new:
        record("both_refused" if old else "refused", cases[0], results["new"][2])
        return
    if old:
        record("old_refused", cases[0], results["old"][2])
    stats["many"] += int(run([tmp/"rows", *exports])[1])
    stats["modules"] += 1
    layout = json.loads((tmp/"new.json").read_text())
    stats["closures"] += len(layout["closures"])
    report = layout["reuse"]
    for key in ("direct", "workers"):
        stats[key] += report[key]
    data = json.dumps([[i,c.row,str(c.x)] for i,c in enumerate(cases)])

    def execute(label):
        output = run(["node", "-e", NODE, tmp/(label+".wasm")], data)[1]
        return [json.loads(line) for line in output.splitlines()]

    actual = execute("new")
    previous = execute("old") if old == 0 else [None]*len(cases)
    for c, expected, (got, used), before in zip(cases, out.splitlines(), actual, previous, strict=True):
        stats[c.kind] += 1
        if str(int(expected)) != got:
            record("wrong", c, expected, got)
        if before and before[1] is not None and used is not None:
            stats["measured"] += 1
            if used > before[1]:
                stats["extra_bytes"] += used - before[1]
                record("increase", c, before[1], used)
        elif before and before[1] is None:
            record("old_trap", c, before[0])


def main():
    global DEADLINE
    start = time.monotonic()
    DEADLINE = start + 285
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed", nargs="?", type=int, default=101)
    parser.add_argument("count", nargs="?", type=int, default=100)
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--show", action="store_true", help="emit source and send interpreter input to stderr")
    args = parser.parse_args()
    if args.count < 1 or args.start < 0:
        parser.error("expected positive count and nonnegative start")
    cases = [generate(args.seed, i) for i in range(args.start, args.start+args.count)]
    if args.show:
        if args.count > 20:
            parser.error("use --show with at most one batch (20 programs)")
        print(program(cases))
        for i,c in enumerate(cases):
            print(c.line(i), end="", file=sys.stderr)
        return
    work = ROOT/".work"
    work.mkdir(exist_ok=True)
    stats = Counter(wrong=0, refused=0, increase=0, measured=0)
    if not (OLD/"yuta-wasm").is_file():
        print("No JOIN baseline, comparing new Wasm with the interpreter only.")
    with tempfile.TemporaryDirectory(dir=work) as folder:
        tmp = Path(folder)
        os.environ.update(LEAN_NUM_THREADS="2", TMPDIR=folder, LEAN_PATH=str(ROOT/".lake/build/lib/lean"))
        probe(tmp)
        for pos in range(0,len(cases),20):
            check(tmp, cases[pos:pos+20], stats)
    print(json.dumps(dict(seed=args.seed, start=args.start, seconds=round(time.monotonic()-start, 2), **stats)))
    return any(stats[k] for k in ("wrong", "refused", "increase", "invalid", "both_refused", "old_trap", "split"))


if __name__ == "__main__":
    sys.exit(main())
