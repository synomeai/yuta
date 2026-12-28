"""After lake build yuta-wasm, run python3 Tests/deep.py [OLD-YUTA-WASM].
The optional baseline enables alternating timing comparisons."""
import json
import pathlib
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parents[1]
HOST = ROOT / "Tests/Host"
WORD = ["Word/Word", "Word/Bytes"]
TOOL = ["Tool/Talk", "Tool/Steps"]
NAMES = ["fib", "tail", "wrap", "sum", "search", "indirect", "even"]
NEW = ROOT / ".lake/build/bin/yuta-wasm"


def run(*cmd, **kw):
    return subprocess.run(cmd, cwd=ROOT, timeout=60, check=True, **kw)


def compile_with(compiler, base, sources):
    files = [ROOT / f"Examples/{f}.yuta" for f in sources]
    names = []
    if sources == WORD:
        files.append(HOST / "Deep.yuta")
        names = ["--", *("Deep." + n for n in NAMES)]
    run(compiler, base, *files, *names)


def compare(before, new):
    # Pool all samples from three fresh VMs, including the reversed order.
    samples = {"fib": [[], []], "search": [[], []]}
    for order in ((before, new), (new, before), (before, new)):
        result = run("node", HOST / "deep-speed.mjs", *order, "--samples", capture_output=True, text=True)
        for line in result.stdout.splitlines():
            key, a, b = json.loads(line)
            for path, times in zip(order, (a, b)):
                samples[key][int(path == new)].extend(times)
    for key, times in samples.items():
        assert all(len(t) == 135 for t in times)
        a, b = map(statistics.median, times)
        print(key, round(a, 2), round(b, 2), round(b/a, 3))


def speed(tmp, old, new):
    before = tmp / "old"
    compile_with(old, before, WORD)
    compare(before, new)
    data = (b"the first line\na different line\n" * 625000)
    for tool, files, arg in [("wc", ["Count/Count", "Tool/Decimal", "Tool/Wc"], ""),
                             ("grep", ["Tool/Grep"], "the")]:
        bases = [tmp / (tool + str(i)) for i in range(2)]
        for compiler, base in zip((old, NEW), bases):
            compile_with(compiler, base, TOOL + files)
        times = [[], []]
        with (tmp / "input").open("w+b") as inp:
            inp.write(data)
            for i in range(18):
                for j in (i % 2, 1 - i % 2):
                    inp.seek(0)
                    start = time.monotonic()
                    run("node", HOST / "launch.mjs", bases[j], arg, stdin=inp, stdout=subprocess.DEVNULL)
                    if i >= 3:
                        times[j].append((time.monotonic()-start)*1000)
        a, b = map(statistics.median, times)
        print(tool, len(data), round(a, 2), round(b, 2), round(b/a, 3))


def main():
    (ROOT / ".work").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT / ".work") as out:
        tmp = pathlib.Path(out)
        new, mutual = tmp / "new", tmp / "mutual.wasm"
        compile_with(NEW, new, WORD)
        run("lake", "env", "lean", "-M", "2000", "--run", "Tests/Deep.lean", mutual)
        run("lake", "env", "lean", "-M", "2000", "--run", "Tests/DeepCheck.lean")
        # An indirect call reads the low 32 bits of the number and traps outside the table.
        for test in ("Deep7", "Deep8"):
            base = tmp / test
            run("lake", "env", "lean", "-M", "2000", "--run", f"Tests/{test}.lean", base)
            run("node", HOST / f"{test.lower()}.mjs", base)
        # Match the single-export worlds in the two SameAnswer counterexamples.
        for name in ("Cases.ov", "Cases.ovRev"):
            base = tmp / name
            run(NEW, base, HOST / "DeepCases.yuta", "--", name)
            run("node", "-e", """
              const assert = require("node:assert/strict");
              const [path, name] = process.argv.slice(1);
              const w = new WebAssembly.Instance(new WebAssembly.Module(require("fs").readFileSync(path))).exports;
              const apply = x => name === "Cases.ov" ? w[name](x, 0n) : w[name](x);
              assert.equal(apply(0n), name === "Cases.ov" ? 7n : 8n);
              assert.throws(() => apply(2n ** 64n - 1n), WebAssembly.RuntimeError);
            """, str(base) + ".wasm", name)
        frames = tmp / "frames.wasm"
        run("lake", "env", "lean", "-M", "2000", "--run", "Tests/Frames.lean", frames)
        run("node", HOST / "frames.mjs", frames)
        run("node", HOST / "deep-memory.mjs", new)
        run("node", "-e", """
          const w = new WebAssembly.Instance(new WebAssembly.Module(require("fs").readFileSync(process.argv[1]))).exports;
          require("assert").strictEqual(w.wide(100000n), 100000n);
          console.log("8192 locals, depth 100000 passed");
        """, str(mutual) + ".wide")
        for n in (1000000, 10000000):
            for mode in ("tail", "wrap", "sum", "indirect", "even"):
                run("node", "--max-old-space-size=512", "--wasm-max-mem-pages=20000",
                    HOST / "deep.mjs", new, mode, str(n))
            run("node", "-e", """
              const w = new WebAssembly.Instance(new WebAssembly.Module(require("fs").readFileSync(process.argv[1]))).exports;
              const start = w.top.value, n = BigInt(process.argv[2]), t = performance.now();
              require("assert").strictEqual(w.mutual(n), n+n/2n);
              console.log("mutual", Number(n), Math.round(performance.now()-t), "ms", Number(w.top.value-start), "bytes");
            """, mutual, str(n))
        limited = subprocess.run(["node", "--wasm-max-mem-pages=8", HOST / "deep.mjs", new, "wrap", "100000"],
                                 capture_output=True, timeout=10)
        assert limited.returncode != 0 and not limited.stdout, limited
        assert b"RuntimeError: linear memory exhausted in Deep.wrap" in limited.stderr, limited
        print("memory exhaustion diagnosed, no result")
        if len(sys.argv) > 1:
            speed(tmp, pathlib.Path(sys.argv[1]).resolve(), new)


if __name__ == "__main__":
    main()
