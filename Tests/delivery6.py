"""A fresh process per operation. Only sender and receiver directory paths cross."""
from pathlib import Path
from shutil import copytree
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
EXE = ROOT / ".lake/build/bin/yuta6"


def call(*args, error=None):
    p = run([EXE, *map(str, args)], capture_output=True, text=True, timeout=30)
    if error is None:
        assert p.returncode == 0, (args, p.stderr)
    else:
        assert p.returncode != 0 and error in p.stderr, (args, error, p.stderr)
    return p.stdout


def test(d):
    src, pkg, state = d / "src", d / "bundle", d / "state"
    copytree(ROOT / "Examples/A6", src)
    call("pack", src, pkg)
    src.rename(d / "offline")
    call("init", state, 7, 8, 9, 12, 37)
    initial = state.read_bytes()
    for ticket in [(0, 8, 9), (7, 0, 9), (7, 8, 0)]:
        call("run", pkg, state, *ticket, "grant", 45, error="wrong world")
        assert state.read_bytes() == initial

    def invoke(action="grant", value=45, gen=9, error=None):
        return call("run", pkg, state, 7, 8, gen, action, value, error=error)

    for name, mark, replacement, error in [
        ("entry.txt", "Store/v1 edit", "Store/v1 other", "entry mismatch"),
        ("entry.txt", "slot", "corrupt", "entry mismatch"),
        ("Write.yuta", "l,pack(Cells(A),v,r)", "v,pack(Cells(A),l,r)", "mismatch"),
        ("Guarantees.yuta", "Impl.Write", "Impl.Other", "unknown Impl.Other"),
        ("Write.yuta", "Impl Write", "Impl Changed", "unknown Impl.Write"),
    ]:
        path = pkg / name
        text = path.read_text()
        assert mark in text
        path.write_text(text.replace(mark, replacement, 1))
        invoke(error=error)
        assert state.read_bytes() == initial
        path.write_text(text)
    (pkg / "extra").touch()
    invoke(error="unexpected package")
    (pkg / "extra").unlink()
    invoke(value=256, error="byte out of range")
    assert "denied spare=45" in invoke("deny")
    assert state.read_bytes() == initial
    assert invoke("retry").splitlines() == [
        "denied spare=45 store-v1 7 8 9 12 37",
        "granted spare=12 store-v1 7 8 10 45 37",
    ]
    invoke(error="wrong world")
    assert state.read_text() == "store-v1 7 8 10 45 37\n"
    assert "spare=45" in invoke(value=37, gen=10)
    assert "spare=37" in invoke(value=37, gen=11)
    assert state.read_text() == "store-v1 7 8 12 37 37\n"
    print("Delivery, recheck, refusal, retry, stale ticket and equal bytes OK")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        test(Path(folder))
