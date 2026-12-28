"""Rows of bytes as WebAssembly: packed, many steps at once, written in place.
First `lake build yuta-wasm`. Needs node 22."""
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
WORD = [ROOT / "Examples/Word/Word.yuta", ROOT / "Examples/Word/Bytes.yuta"]
HOST = ROOT / "Tests/Host"
with tempfile.TemporaryDirectory() as tmp:
    def made(name, files, functions):
        out = pathlib.Path(tmp) / name
        subprocess.run([ROOT / ".lake/build/bin/yuta-wasm", out, *WORD, *(HOST / f for f in files), "--", *functions], check=True)
        return out
    rows = made("rows", ["Rows.yuta", "Row.yuta", "Index.yuta", "Next.yuta"], [*("Main." + f for f in "sum flips rev cat find nth set hist".split()), "Row.hist", "Row.neg", *("Index." + f for f in "peek poke two drop rest".split()), "Next.new", "Next.same", "Next.last"])
    alias = made("alias", ["Row.yuta", "Alias.yuta", "Fresh.yuta", "Share.yuta"],
                 ["Alias.copyOf", "Alias.two", "Fresh.broken", "Share.field", "Share.capture", "CopyCell.go"])
    failed = subprocess.run(["node", HOST / "rows.mjs", rows, alias]).returncode
    # Random functions that hold several rows at once.
    for seed in "123":
        there = pathlib.Path(tmp) / seed
        there.mkdir()
        subprocess.run([sys.executable, ROOT / "Tests/together.py", seed, there], check=True)
        base = made(f"together{seed}", ["Row.yuta", there / "Random.yuta"], [f"Random.{x}{k}" for k in range(12) for x in "fg"])
        failed += subprocess.run(["node", HOST / "together.mjs", base, there / "random.json"]).returncode
    failed += subprocess.run([sys.executable, ROOT / "Tests/row_arms.py"]).returncode
    sys.exit(failed != 0)
