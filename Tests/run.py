"""Run the tests of the language: python3 Tests/run.py [NAME ...]

First `lake build yuta Tests source-meaning one-link one-parser round-trip host
qualified arithmetic-forms compiled yuta-wasm`. With names, only the tests that contain one of them. About ten minutes on four cores."""
import concurrent.futures
import pathlib
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parents[1]
BIN = ".lake/build/bin/"
LEAN = ["lake", "env", "lean", "--run"]
# The long ones first.
TESTS = [
    [BIN + "one-parser"],
    [sys.executable, "Tests/codegen.py"],
    [sys.executable, "Tests/examples.py"],
    [BIN + "source-meaning", "holes", "4000"],
    [BIN + "one-link", "long"],
    [sys.executable, "Tests/search.py"],
    [sys.executable, "Tests/window.py"],
    [sys.executable, "Tests/induction.py"],
    [sys.executable, "Tests/conflict.py"],
    LEAN + ["Tests/OneLexer.lean"],
    [sys.executable, "Tests/one.py"],
    LEAN + ["Tests/OneReread.lean"],
    [BIN + "source-meaning", "4000"],
    [BIN + "qualified", "4000"],
    [sys.executable, "Tests/outside.py"],
    [sys.executable, "Tests/long.py"],
    [sys.executable, "Tests/tools.py"],
    [sys.executable, "Tests/tools.py", "wasm"],
    [sys.executable, "Tests/worker.py"],
    [sys.executable, "Tests/compiled.py"],
    [sys.executable, "Tests/typed_random.py"],
    [sys.executable, "Tests/random_wasm.py", "17", "18", "--mix", "--ordered", "--inputs", "14", "--smoke"],
    [sys.executable, "Tests/random_defs.py", "17", "12"],
    [sys.executable, "Tests/rows.py"],
    [sys.executable, "Tests/seek.py"],
    [sys.executable, "Tests/found.py"],
    [sys.executable, "Tests/deep.py"],
    [BIN + "arithmetic-forms"],
    LEAN + ["Tests/WasmMemoryExamples.lean"],
    ["bash", "research/MemoryReuse/verify-complete.sh"],
    [sys.executable, "Tests/spec_parts.py"],
    [sys.executable, "Tests/pieces.py"],
    [sys.executable, "Tests/one_limits.py"],
    LEAN + ["Tests/SourceGaps.lean"],
    LEAN + ["Tests/OneGenerate.lean"],
    [sys.executable, "Tests/lex_search.py"],
    [sys.executable, "Tests/diagnostics.py"],
    [sys.executable, "Tests/ecosystem.py"],
    [BIN + "round-trip", "20000", *map(str, sorted((ROOT / "Examples").rglob("*.yuta")))],
    [sys.executable, "Tests/choose.py"],
    [sys.executable, "Tests/chain.py"],
    [sys.executable, "Tests/growth.py"],
    [sys.executable, "Tests/layers.py"],
]


def run(cmd):
    start = time.time()
    p = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
    return cmd, p, time.time() - start


wanted = [t for t in TESTS if not sys.argv[1:] or any(a in " ".join(t) for a in sys.argv[1:])]
failed = 0
with concurrent.futures.ThreadPoolExecutor(4) as pool:
    for f in concurrent.futures.as_completed([pool.submit(run, t) for t in wanted]):
        cmd, p, seconds = f.result()
        text = (p.stdout + p.stderr).strip()
        name = " ".join(c for c in cmd if c not in LEAN and c != sys.executable)[:60]
        print(f"{'ok  ' if p.returncode == 0 else 'FAIL'} {seconds:4.0f}s {name}: {text.splitlines()[-1][:120] if text else ''}", flush=True)
        if p.returncode:
            failed += 1
            print(text[-3000:], flush=True)
print(f"{len(wanted) - failed} of {len(wanted)} passed")
sys.exit(failed > 0)
