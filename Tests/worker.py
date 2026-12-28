"""`yuta build --worker`: the modules answer requests without anything of Node.js.

Workers give the import of a .wasm file as a compiled module. Node.js has the
same web interfaces, so worker.mjs supplies that import and hides the rest."""
import pathlib
import subprocess
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]
YUTA = ROOT / ".lake/build/bin/yuta"
TOOL = ["Tool/Talk", "Tool/Steps"]
BUILDS = [("wc", TOOL + ["Count/Count", "Tool/Decimal", "Tool/Wc"], []), ("grep", TOOL + ["Tool/Grep"], []),
          ("copy", ["Copy/Wanted", "Outside/Careful", "Copy/Copy", "Copy/Safe"], []),
          ("flip", ["Word/Word"], ["--", "Word.flipByte"]), ("upgrade", ["Format/Spec", "Format/Direct"], ["--", "upgrade"])]

with tempfile.TemporaryDirectory() as tmp:
    out = pathlib.Path(tmp)

    def build(name, files, function):
        return subprocess.run([YUTA, "build", "--worker", *(ROOT / f"Examples/{f}.yuta" for f in files), "--", out / name, *function],
                              capture_output=True, text=True)

    for b in BUILDS:
        p = build(*b)
        assert p.returncode == 0 and "experimental" in p.stderr, p
    assert {f.name for f in out.iterdir()} == {n + e for n, _, _ in BUILDS for e in (".mjs", ".wasm")}
    subprocess.run(["node", ROOT / "Tests/Host/worker.mjs", out], check=True, timeout=90)

    # Nothing is replaced, and one file is not left without the other.
    before = (out / "flip.wasm").read_bytes()
    p = build(*BUILDS[3])
    assert p.returncode == 1 and (out / "flip.wasm").read_bytes() == before, p
    (out / "flip.wasm").unlink()
    p = build(*BUILDS[3])
    assert p.returncode == 1 and not (out / "flip.wasm").exists(), p
    p = build("a b", *BUILDS[3][1:])
    assert p.returncode == 1 and "for the name of a Worker" in p.stderr and not any(out.glob("a b*")), p
print("yuta build --worker: requests, streams, refusals and files passed")
