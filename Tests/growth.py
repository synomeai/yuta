"""Reading the free names of nested calls must not copy every inner list."""
import pathlib
import subprocess
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
BIN = ROOT / ".lake/build/bin/yuta"

with tempfile.TemporaryDirectory() as folder:
    path = pathlib.Path(folder) / "Deep.yuta"
    for depth in (4096, 8192, 16384):
        body = "S(" * depth + "Z" + ")" * depth
        path.write_text("Library Deep { data N { Z; S(N); } fn f:N { " + body + " } }\n")
        p = subprocess.run([BIN, path], capture_output=True, text=True, timeout=4)
        assert (p.returncode, p.stdout, p.stderr) == (0, "checked\n", ""), (depth, p)
print("nested calls: passed")
