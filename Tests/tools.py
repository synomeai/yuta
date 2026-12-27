"""The tools of Examples/Tool against the tools of the system, on real files."""
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
HOST = ROOT / ".lake/build/bin/tool-host"
FIRST = ["Word/Word", "Word/Bytes", "Tool/Talk", "Tool/System"]
WC = FIRST + ["Count/Count", "Tool/Decimal", "Tool/Wc"]
GREP = FIRST + ["Tool/Grep"]


def ours(files, arg, data):
    p = subprocess.run([HOST, *(ROOT / f"Examples/{f}.yuta" for f in files), "--", arg], input=data, capture_output=True)
    assert not p.stderr, p.stderr.decode()
    return p.returncode, p.stdout


def grep(arg, data):
    p = subprocess.run(["grep", "-aF", "-e", arg], input=data, capture_output=True, env={"LC_ALL": "C", "PATH": "/usr/bin:/bin"})
    return p.returncode, p.stdout


inputs = [b"", b"ab\nxab", b"\n\n", b" \t a\x0bb\x0c\r\n", bytes(range(256)) * 3,
          (ROOT / "README.md").read_bytes(), (ROOT / "docs/hypotheses.md").read_bytes()[:140000]]
bad = 0
for data in inputs:
    want = f"{data.count(10)} {len(data.split())} {len(data)}\n".encode()
    got = ours(WC, "", data)
    if got != (0, want):
        bad += 1
        print("wc", len(data), got, want)
    for arg in ["", "b", "証明", "UK-H4", "zzzz"]:
        if ours(GREP, arg, data) != grep(arg, data):
            bad += 1
            print("grep", arg, len(data))
print(f"tools: {len(inputs)} inputs, {bad} differ")
sys.exit(bad > 0)
