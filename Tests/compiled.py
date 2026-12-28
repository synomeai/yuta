"""The compiler to WebAssembly: random programs against `Surface.Meaning`, and
arithmetic against big integers, and functions as words. python3 Tests/compiled.py [PROGRAMS]

First `lake build yuta compiled yuta-wasm`. Needs node 22. `Tests/tools.py wasm` runs
the tools."""
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
count = sys.argv[1] if len(sys.argv) > 1 else "2000"
failed = 0
with tempfile.TemporaryDirectory() as tmp:
    for holes in ([], ["holes"]):
        out = pathlib.Path(tmp) / ("holes" if holes else "plain")
        out.mkdir()
        made = subprocess.run([BIN / "compiled", count, out, *holes], capture_output=True, text=True, check=True).stdout
        print(made, end="")
        failed += " 0 not," not in made or ", 0 differ" not in made
        failed += subprocess.run(["node", ROOT / "Tests/Host/programs.mjs", out]).returncode
    base = pathlib.Path(tmp) / "numbers"
    names = "addByte flipByte addU64 flipU64 add sub less mulByte mul".split()
    files = ["Word/Word", "Word/Bytes", "Tool/Decimal"]
    subprocess.run([BIN / "yuta-wasm", base, *(ROOT / f"Examples/{f}.yuta" for f in files),
                    "--", *("Word." + n for n in names), "Decimal.ten"], check=True)
    failed += subprocess.run(["node", ROOT / "Tests/Host/numbers.mjs", base]).returncode
    base = pathlib.Path(tmp) / "functions"
    subprocess.run([BIN / "yuta-wasm", base, *(ROOT / f"Examples/{f}.yuta" for f in files[:2]), ROOT / "Tests/Host/Functions.yuta",
                    "--", "Main.far", "Main.none", "Main.held", "Main.call", "Layout.pair", "Layout.same"], check=True)
    failed += subprocess.run(["node", ROOT / "Tests/Host/functions.mjs", base]).returncode
    base = pathlib.Path(tmp) / "reuse"
    reuse = "spin twins twice read delayed force together erased bench churn grow shift vary alternate".split()
    subprocess.run([BIN / "yuta-wasm", base, *(ROOT / f"Examples/{f}.yuta" for f in files[:2]),
                    ROOT / "Tests/Host/Reuse.yuta", "--", *("Reuse." + n for n in reuse)], check=True)
    failed += subprocess.run(["node", ROOT / "Tests/Host/reuse.mjs", base]).returncode
    base = pathlib.Path(tmp) / "pool"
    subprocess.run([BIN / "yuta-wasm", base, ROOT / "Examples/Word/Word.yuta", ROOT / "Tests/Host/Pool.yuta",
                    "--", "Pool.bench", "Pool.cycle", "Pool.remove", "Pool.seed"], check=True)
    shared = pathlib.Path(tmp) / "shared"
    subprocess.run([BIN / "yuta-wasm", shared, ROOT / "Examples/Word/Word.yuta", ROOT / "Tests/Host/Pool.yuta",
                    "--", "Pool.shared"], check=True)
    failed += subprocess.run(["node", ROOT / "Tests/Host/pool.mjs", base, shared]).returncode
    base = pathlib.Path(tmp) / "forest"
    subprocess.run([BIN / "yuta-wasm", base, ROOT / "Examples/Word/Word.yuta", ROOT / "Tests/Host/Forest.yuta",
                    "--", "Forest.tree", "Forest.heaps", "Forest.two", "Forest.cells", "Forest.mutual"], check=True)
    failed += subprocess.run(["node", ROOT / "Tests/Host/forest.mjs", base]).returncode
    base = pathlib.Path(tmp) / "once"
    subprocess.run([BIN / "yuta-wasm", base, ROOT / "Examples/Word/Word.yuta", ROOT / "Tests/Host/Once.yuta",
                    "--", "Once.bench"], check=True)
    failed += subprocess.run(["node", ROOT / "Tests/Host/once.mjs", base]).returncode
    from many import check
    failed += check(ROOT, tmp)
    # What `yuta` calls unfinished is refused for every function, also where the hole is not used.
    source = ROOT / "Tests/Host/Unfinished.yuta"
    base = pathlib.Path(tmp) / "unfinished"
    ran = [subprocess.run(c, capture_output=True, text=True) for c in
           ([BIN / "yuta", source], [BIN / "yuta-wasm", base, source, "--", "Main.g"])]
    good = all(p.returncode == 1 and (p.stdout + p.stderr).startswith("unfinished") for p in ran)
    good = good and not any(base.with_suffix(s).exists() for s in (".wasm", ".json"))
    print("unfinished: refused" if good else f"unfinished: NOT refused {ran}")
    failed += not good
sys.exit(failed > 0)
