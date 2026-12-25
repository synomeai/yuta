"""Toolchain parts written in .yuta, compared with the Lean code generator."""
from pathlib import Path
from subprocess import run

root = Path(__file__).resolve().parent.parent
cli = root / ".lake/build/bin/yuta-old"
ex = root / "Examples/Toolchain"
spec = ex / "Frame/Spec.yuta"
parts = {n: (ex / f"Frame/{n}.yuta", ex / f"Frame/{n}Proof.yuta") for n in ("Direct", "Routed")}


def call(*args, stdin=None):
    p = run([cli, *args], input=stdin, text=True, capture_output=True, timeout=120)
    return p.returncode, p.stdout, p.stderr


def frame():
    p = run(["lake", "env", "lean", "--run", "Tests/ToolchainFrame.lean", "5"],
            cwd=root, text=True, capture_output=True, check=True)
    rows = [line.split("\t") for line in p.stdout.splitlines()]
    assert len(rows) == 1365, len(rows)
    source = "".join(x + "\n" for x, _ in rows)
    for name, files in parts.items():
        code, out, err = call("verify", spec, *files, "--batch", "frame", stdin=source)
        assert code == 0 and out.splitlines() == [y for _, y in rows], (name, err)
    for old, new in (("Direct", "Routed"), ("Routed", "Direct")):
        a, b = parts[old], parts[new]
        code, _, err = call("exchange", spec, a[0], b[0], "--proofs", a[1], b[1])
        assert code == 0, err
    print("frame: 1365 field lists match UK4 for both parts, exchange both ways")


def broken():
    text = parts["Direct"][0].read_text()
    right = "Place(g,Child) => Live(Dead(g))"
    assert right in text
    for wrong in ("Place(g,Child) => Dead(Live(g))", "Place(g,Child) => Live(g)"):
        code, out, _ = call("verify", spec, "/dev/stdin", parts["Direct"][1],
                            stdin=text.replace(right, wrong))
        assert code == 1 and not out, wrong
    print("frame: 2 misplaced layouts rejected")


def reach():
    expected = {
        "TwoFields": "unknown type Word",
        "TokenList": "expected a closed, nullary parameter type",
        "Tree": "unknown type Node",
        "TwoInputs": "expected: )",
        "Context": "cyclic dependencies",
        "Drop": "used 0 times",
        "Twice": "used 2 times",
        "Generic": "wrong type arguments",
    }
    for name, message in expected.items():
        code, _, err = call("check", ex / f"Probes/{name}.yuta")
        assert code != 0 and message in err, (name, err)
    print(f"probes: {len(expected)} shapes a language processor needs are still refused by the part syntax")


if __name__ == "__main__":
    frame()
    broken()
    reach()
