"""Run from the repository root. --full includes record 16.
--lets runs just the compiler scaling test after lake build yuta-wasm.
YUTA_BINS=old:previous:new compares several builds of yuta, in that order.
--corpus compares command exports in Examples and Tests/Host.
--linked checks additional combinations of clients and implementations.
"""
import ctypes
import functools
import json
import os
from pathlib import Path
import re
import signal
import statistics
import subprocess
import sys
import tempfile
import time

BINS = os.environ.get("YUTA_BINS", ".lake/build/bin/yuta").split(":")
WORD = ["Examples/Word/Word.yuta"]
BYTES = WORD + ["Examples/Word/Bytes.yuta"]
EXAMPLES = [
    ("Count.size", ["Examples/Count.yuta"]),
    ("Deep.fib", ["Examples/Deep.yuta"]),
    ("Word.flipByte", WORD),
    ("Bytes.size", BYTES),
    ("Count.count", BYTES + ["Examples/Count/Count.yuta"]),
]


def source(kind, n):
    if kind == "record":
        rows = "".join(f"data T{i+1} {{ C{i}(T{i}, T{i}); }} " for i in range(n))
        return "Spec A { data T0 { X; Y; } " + rows + f"fn f(x:T{n}):T{n} {{ x }} }}"
    if kind == "chain":
        rows = "".join(f"fn f{i+1}(x:L):L {{ f{i}(f{i}(x)) }} " for i in range(n))
        return ("Spec A { data L { Nil; Cons(L); } fn f0(x:L):L { Cons(x) } "
                + rows + f"fn f(x:L):L {{ f{n}(x) }} }}")
    x = "v"
    lets = ""
    for i in range(n):
        lets += f"let z{i}: Bit = match {x} {{ 0 => 1; 1 => 0; }}; "
        x = f"z{i}"
    head = "Spec A { data Bit { 0; 1; } "
    if kind == "type":
        return (head + "type L { Nil; Cons(Bit,L); } fn f(x:L):L { match x { Nil => Nil; Cons(v,r) => "
                + lets + "Cons(" + x + ",f(r)); } } }")
    return (head + "data Byte { B(Bit,Bit,Bit,Bit,Bit,Bit,Bit,Bit) = 0; } data Bytes { End; More(Byte,Bytes); } "
            "fn f(xs:Bytes,v:Bit):Bytes { let ys:Bytes = match xs { End => End; More(x,r) => More(x,r); }; "
            + lets + "More(B(0,0,0,0,0,0,0," + x + "),ys) } }")


@functools.cache
def has_time_l():
    if sys.platform != "darwin":
        return False
    probe = subprocess.run(["/usr/bin/time", "-l", "/usr/bin/true"], capture_output=True, timeout=5)
    return b"maximum resident set size" in probe.stderr


def timed(cmd, data=b"", *, env=None, timeout=30):
    # On restricted macOS, time -l fails at sysctl(kern.clockrate).
    # wait4 returns the same maximum resident set size in bytes.
    wrapped = len(cmd) > 1 and cmd[1] == "build" and has_time_l()
    if wrapped:
        cmd = ["/usr/bin/time", "-l", *cmd]
    lib = ctypes.CDLL(None)
    info = (ctypes.c_uint64 * 12)()

    def over_limit(pid):
        if sys.platform == "darwin":
            if wrapped:
                child = ctypes.c_int()
                if lib.proc_listchildpids(pid, ctypes.byref(child), ctypes.sizeof(child)) <= 0:
                    return False
                pid = child.value
            return lib.proc_pidinfo(pid, 4, 0, info, 96) > 0 and info[1] > 4 << 30
        try:
            return int(Path(f"/proc/{pid}/statm").read_text().split()[1]) * os.sysconf("SC_PAGE_SIZE") > 4 << 30
        except FileNotFoundError:
            return False

    start = time.monotonic()
    with tempfile.TemporaryFile(dir=".work") as log, tempfile.TemporaryFile(dir=".work") as inp:
        inp.write(data)
        inp.seek(0)
        p = subprocess.Popen(cmd, stdin=inp, stdout=log, stderr=log, start_new_session=True, env=env)
        while True:
            pid, status, usage = os.wait4(p.pid, os.WNOHANG)
            if pid:
                p.returncode = os.waitstatus_to_exitcode(status)
                break
            if time.monotonic() - start > timeout or over_limit(p.pid):
                os.killpg(p.pid, signal.SIGKILL)
                p.wait()
                raise TimeoutError
            time.sleep(.002)
        elapsed = time.monotonic() - start
        log.seek(0)
        msg = log.read().decode(errors="surrogateescape")
        if p.returncode:
            raise subprocess.CalledProcessError(p.returncode, cmd, output=msg)
        rss = usage.ru_maxrss / (2**20 if sys.platform == "darwin" else 1024)
        if wrapped:
            rss = int(re.search(r"(\d+)\s+maximum resident set size", msg)[1]) / 2**20
        return elapsed * 1000, rss, msg


def build(binary, files, name, out, *, timeout=30):
    out.unlink(missing_ok=True)
    if name is None:
        # Outside.own supplies these five modules when building a Tool.
        files = [p for p in files if str(p) not in WORD + [
            "Examples/Word/Bytes.yuta", "Examples/Outside/System.yuta",
            "Examples/Outside/Tool.yuta", "Examples/Outside/World.yuta"]]
    cmd = [binary, "build", *files, "--", out]
    if name:
        cmd.extend(["--", name])
    ms, rss, _ = timed(cmd, timeout=timeout)
    return ms, rss, *extract(out)


def extract(out):
    script = out.read_text()
    wasm = bytes.fromhex(re.search(r"Buffer.from\('([a-f0-9]+)', 'hex'", script)[1])
    layout = json.JSONDecoder().raw_decode(script.split("const machine = instantiate(code, ")[1])[0]
    return wasm, layout


def runtime(d, name, builds):
    # One fresh instance per version. Exclude instantiation, input and warmup.
    script = """
    import {open} from './Tests/Host/open.mjs';
    const [base, name] = process.argv.slice(1);
    const m = open(base);
    const args = name === 'Deep.fib' ? [12n] : name === 'Word.flipByte' ? [5n]
      : m.putBytes(Buffer.alloc(128, 7));
    const want = {'Deep.fib':144n, 'Word.flipByte':250n, 'Bytes.size':128n}[name];
    const f = m.wasm[name];
    const run = () => {
      let result;
      const t = performance.now();
      for (let i=0; i<10000; i++) result = f(...args);
      if (result !== want) throw Error(String(result));
      return performance.now()-t;
    };
    run();
    console.log([run(), run(), run()].sort((a,b) => a-b)[1]);
    """
    values = []
    for wasm, layout in builds:
        base = d / "node"
        base.with_suffix(".wasm").write_bytes(wasm)
        base.with_suffix(".json").write_text(json.dumps(layout))
        values.append(float(timed(["node", "--input-type=module", "-e", script, base, name])[2]))
    print("|" + name + "|" + "|".join(f"{t:.3f}" for t in values) + "|", flush=True)


def bench(d, label, files, name):
    builds = []
    print("|" + label, end="", flush=True)
    for j, binary in enumerate(BINS):
        out = d / f"out{j}"
        try:
            runs = [build(binary, files, name, out) for _ in range(3)]
        except TimeoutError:
            print("|30秒超", end="", flush=True)
            continue
        _, _, wasm, layout = runs[0]
        assert all(r[2] == wasm for r in runs)
        builds.append((wasm, layout))
        reuse = layout["reuse"]
        mark = "有" if reuse["direct"] or reuse["workers"] else "無"
        ms = statistics.median(r[0] for r in runs)
        rss = max(r[1] for r in runs)
        print(f"|{ms:.1f} / {rss:.1f} / {len(wasm)} / {mark}", end="", flush=True)
    print("|", flush=True)
    return builds


def corpus():
    paths = sorted(Path("Examples").rglob("*.yuta")) + sorted(Path("Tests/Host").rglob("*.yuta"))
    sources = {p: re.sub(r"//.*", "", p.read_text()) for p in paths}
    modules = {}
    for p, s in sources.items():
        for name in re.findall(r"\bSpec\s+(?:\([^)]*\)\s*:\s*)?(\w+)\s*\{", s):
            modules.setdefault(name, []).append(p)

    def collect(p, seen):
        if p in seen:
            return []
        seen.add(p)
        uses = re.findall(r"\buse\s+(\w+)|\b(?:Impl|Proof)\s+\w+\s*:\s*(\w+)", sources[p])
        files = []
        for a, b in uses:
            if opts := modules.get(a or b):
                dep = max(opts, key=lambda x: (x.parent == p.parent, len(x.parts)))
                if p.stem == "DeepTool" and a == "Main":
                    dep = p.with_name("Rows.yuta")
                if p.name == "Switch.yuta" and b == "Switch":
                    dep = p
                files.extend(collect(dep, seen))
        return files + [p]

    def functions(p):
        parts = re.split(r"\b(?:Spec|Impl|Proof)\s+(?:\([^)]*\)\s*:\s*)?(\w+)(?:\s*:\s*(\w+))?", sources[p])
        for mod, spec, body in zip(parts[1::3], parts[2::3], parts[3::3]):
            for fn in re.findall(r"\bfn\s+(\w+)", body):
                yield (spec or mod) + "." + fn

    if "--linked" in sys.argv:
        groups = {
            "Allocator": ["Spec FirstFit Laws Client", "Spec Last Laws Client"],
            "Array": ["../Word/Word Spec Row Client", "../Word/Word Spec Log Client"],
            "Bounded": ["Spec Line Client", "Spec Halves History", "Spec Proof Rotation"],
            "Box": ["Spec Twice Client"],
            "Codegen": ["Spec Proof Direct"],
            "Copy": ["../Word/Word ../Word/Bytes ../Outside/System ../Outside/World Wanted ../Outside/Tool ../Outside/Careful Safe Copy"],
            "Lexer": ["Spec Proof Direct"],
            "Loans": ["Spec Shelf Promises Client", "Spec Slips Promises Client"],
            "Notes": ["Protocol Spec Proof Impl", "Protocol Spec Impl Proof Run"],
            "Parser": ["Grammar Sets Action Spec Brackets Lookahead DescentProof Descent",
                       "Grammar Sets Action Spec Brackets Lookahead MachineProof Machine"],
            "Queue": ["Spec Chain Client", "Spec Tagged Client"],
            "Sort": ["Spec Direct Order"],
        }
        for folder, sets in groups.items():
            for seq in sets:
                files = [Path(os.path.normpath(Path("Examples") / folder / (x+".yuta"))) for x in seq.split()]
                names = list(dict.fromkeys(functions(files[-1])))
                if folder == "Copy":
                    names = [None]
                elif folder in ("Parser", "Codegen", "Lexer", "Notes", "Bounded"):
                    public = set(functions(Path("Examples") / folder / "Spec.yuta"))
                    names = [n for n in names if n in public or not n.startswith(folder + ".")]
                yield str(Path("linked") / folder / "-".join(x.stem for x in files)), files, names
        return
    for p in paths:
        files = collect(p, set())
        names = list(dict.fromkeys(functions(p)))
        if re.search(r"Impl\s+\w+\s*:\s*Tool\b", sources[p]) and p.stem != "Careful":
            names = [None]
        elif not names:
            # Still pass proof-only files to the compiler.
            names = [None]
        yield str(p), files, names


def small_value(types, key, seen=()):
    """Construct a finite command argument, preferring nonrecursive cases."""
    if key in seen:
        raise ValueError(key)
    ty = types[key]
    if "below" in ty:
        return "0"
    if "bytes" in ty:
        return ty["bytes"][0]
    rows = [("", ty["pair"])] if "pair" in ty else ty["makers"]
    for maker, fields in sorted(rows, key=lambda row: len(row[1])):
        try:
            xs = [small_value(types, k, seen + (key,)) for k in fields if k is not None]
            return maker + ("(" + ",".join(xs) + ")" if xs else "")
        except ValueError:
            pass
    raise ValueError(key)


def answers(outputs, layout, name):
    args = []
    if name:
        args = [small_value(layout["types"], k) for k in layout["functions"][name]["args"]]
    results = [timed([out, *args], b"one two\n" if not name else b"")[2] for out in outputs]
    assert len(set(results)) == 1, (name, args, results)


def compare(d):
    # Optional path prefixes let slow groups run separately.
    prefixes = tuple(a for a in sys.argv[1:] if not a.startswith("--"))
    for label, files, names in corpus():
        if prefixes and not label.startswith(prefixes):
            continue
        incomplete = False
        for name in names:
            if incomplete and name:
                continue
            errors = []
            results = []
            builds = []
            for j, binary in enumerate(BINS):
                try:
                    entry = build(binary, files, name, d / f"out{j}")
                    results.append(entry[2])
                    builds.append(entry[2:])
                except subprocess.CalledProcessError as err:
                    if err.returncode != 1:
                        raise
                    errors.append(err.output)
                    results.append(None)
                except TimeoutError:
                    results.append(b"")
            # These errors occur before the command resolves its function.
            incomplete = len(errors) == 3 and all("nothing fills " in e or e.startswith("unfinished") for e in errors)
            if len(set(results)) > 1 and all(results):
                answers([d / f"out{j}" for j in range(3)], builds[0][1], name)
            if b"" in results:
                print(label, name, *("30秒超" if w == b"" else len(w) if w else "-" for w in results),
                      "未比較", flush=True)
                continue
            if results[1] != results[2]:
                raise AssertionError((label, name, "changed after inline limit"))
            print(label, name, *(len(w) if w else "-" for w in results),
                  "same" if len(set(results)) == 1 else "DIFF", flush=True)


def lets(d):
    # Time only Compile.named. Separate process times for check and build
    # fluctuate by more than the entire code generation time.
    times = {}
    src = d / "Lets.yuta"
    for n in (200, 400, 200, 400):
        rows = [f"let v{i}: U64 = add(v{i-1},x);" for i in range(1, n)]
        src.write_text("Spec Lets { use Word; fn f(x: U64): U64 { let v0: U64 = x;\n"
                       + "\n".join(rows) + f"\nv{n-1} }} }}")
        cmd = [".lake/build/bin/yuta-wasm", d / "lets", *WORD, src, "--", "Lets.f"]
        _, _, log = timed(cmd, env=dict(os.environ, YUTA_BUILD_TIME="1"))
        elapsed = int(re.search(r"compile_ns (\d+)", log)[1])
        times[n] = min(times.get(n, elapsed), elapsed)
    ratio = times[400] / times[200]
    print(f"let 200 → 400: {ratio:.2f}×", flush=True)
    if ratio >= 3.5:
        raise AssertionError(("let scaling", times))


def main():
    os.environ["LEAN_NUM_THREADS"] = "2"
    Path(".work").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=".work") as folder:
        d = Path(folder)
        if "--corpus" in sys.argv or "--linked" in sys.argv:
            assert len(BINS) == 3, "set YUTA_BINS to three builds"
            return compare(d)
        lets(d)
        if "--lets" in sys.argv:
            return
        src = d / "A.yuta"
        for kind in ("match", "type", "chain", "record"):
            for n in (2, 4, 8, 16) if "--full" in sys.argv or kind != "record" else (2, 4, 8):
                src.write_text(source(kind, n))
                bench(d, f"{kind} {n}", [src], "A.f")
        examples = {name: bench(d, name, files, name) for name, files in EXAMPLES}
        for name in ("Deep.fib", "Word.flipByte", "Bytes.size"):
            runtime(d, name, examples[name])


if __name__ == "__main__":
    main()
