"""The code generator written in yuta: its proof is accepted, and wrong generators are not.

The proof takes half a minute, so this is apart from `one.py`.
"""
import pathlib
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
HERE = ROOT / "Examples/One/Codegen"
BIN = ROOT / ".lake/build/bin/yuta"
SPEC, DIRECT, PROOF = (HERE / f"{n}.yuta" for n in ("Spec", "Direct", "Proof"))


def verdict(direct):
    p = subprocess.run([BIN, SPEC, direct, PROOF], capture_output=True, text=True, timeout=1500)
    return p.returncode, (p.stdout + p.stderr).strip()


# What does not exist at run time gets code, a wrong slot is read, a pair gets a
# wrong bit, and an arm is compiled in another scope.
for old, new, law, why in [
    ("Off => Absent; On => c;", "Off => c; On => c;", "only_keep", "the two sides differ"),
    ("On => Slot(whole)", "On => Slot(Zero)", "reads", "type mismatch"),
    ("Pair(a, only", "Pair(b, only", "same", "the two sides differ"),
    ("Case(f, code(t, l)", "Case(f, code(t, Has(On, l))", "finds", "the two sides differ"),
]:
    source = DIRECT.read_text()
    assert source.count(old) == 1, old
    with tempfile.TemporaryDirectory() as d:
        bad = pathlib.Path(d) / DIRECT.name
        bad.write_text(source.replace(old, new))
        code, out = verdict(bad)
    print(f"{law}: {out.splitlines()[0]}", flush=True)
    assert code == 1 and "Proof.yuta" in out and why in out, (law, out)

if "--quick" not in sys.argv:
    assert verdict(DIRECT) == (0, "checked")
print("code generator in yuta: passed")
