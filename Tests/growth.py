"""Scaling checks for nested calls, declaration tables and module lookup."""
import pathlib
import subprocess
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
BIN = ROOT / ".lake/build/bin/yuta"


def check(folder, sources):
    paths = []
    for i, source in enumerate(sources):
        path = pathlib.Path(folder) / f"Input{i}.yuta"
        path.write_text(source + "\n")
        paths.append(path)
    p = subprocess.run([BIN, *paths], capture_output=True, text=True,
                       timeout=min(4, deadline - time.monotonic()))
    assert (p.returncode, p.stdout, p.stderr) == (0, "checked\n", ""), (sources[0][:80], p)


with tempfile.TemporaryDirectory() as folder:
    deadline = time.monotonic() + 9.5
    for depth in (4096, 8192, 16384):
        body = "S(" * depth + "Z" + ")" * depth
        check(folder, ["Library Deep { data N { Z; S(N); } fn f:N { " + body + " } }"])
    for length, chain in ((768, False), (512, True)):
        fns = []
        for i in range(length):
            body = f"f{i-1}(x)" if chain and i else "x"
            fns.append(f"fn f{i}(x:N):N {{ {body} }}")
        check(folder, ["Library F { data N { Z; } " + "\n".join(fns) + " }"])
    types = [f"data N{i} {{ Z{i}; }}" for i in range(768)]
    check(folder, ["Library D { " + "\n".join(types) + " }"])
    for chain in (False, True):
        modules = []
        for i in range(384):
            use = f"use M{i-1}; " if chain and i else ""
            modules.append(f"Library M{i} {{ {use}{types[i]} }}")
        check(folder, modules)
    parts = []
    for i in range(128):
        parts.extend([f"Spec Q{i} {{ {types[i]} fn f{i}: N{i}; }}",
                      f"Impl I{i} : Q{i} {{ fn f{i} {{ Z{i} }} }}"])
    check(folder, parts)
print("nested calls and declaration growth: passed")
