"""Exercise generation using just the spec; check and deploy without the generator."""
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"


def test(d):
    # The working directory has no implementation, proof or hidden catalog.
    def call(tool, *args, code=0):
        p = run([BIN / tool, *map(str, args)], cwd=d, timeout=30,
                capture_output=True, text=True)
        assert p.returncode == code, (args, p.returncode, p.stdout, p.stderr)
        return p.stdout + p.stderr

    strict = d / "strict.yuta"
    weak = d / "weak.yuta"
    copyfile(ROOT / "Examples/A6/Buffer.yuta", strict)
    copyfile(ROOT / "Examples/A7/Weak.yuta", weak)
    strong = call("yuta7", "--probe-store", strict, "full")
    assert "goals=1 candidates=36 checked=36" in strong
    assert "outcomes: goals=36 candidates=1 checked=1" in strong
    assert "verified=1" in strong and "ambiguity:" not in strong
    relaxed = call("yuta7", "--probe-store", weak, "weak")
    assert "ambiguity: Denied has 6 observed outcomes" in relaxed
    assert "Denied: spare=12 left=45 right=37" in relaxed
    assert "ambiguity: Granted" not in relaxed
    assert "verified=6" in relaxed
    assert "unknown" in call("yuta7", "--fuel", "0", strict, "unknown", code=1)
    assert not (d / "unknown").exists()

    call("yuta7", strict, "repeat")
    for name in ["Buffer.yuta", "Write.yuta", "Guarantees.yuta"]:
        assert (d / "full/1" / name).read_bytes() == (d / "repeat/1" / name).read_bytes()

    saved = ROOT / "Examples/A7/Generated"
    for name in ["Write.yuta", "Guarantees.yuta"]:
        assert (saved / name).read_bytes() == (d / "full/1" / name).read_bytes()
    assert (saved / "Counterexample.yuta").read_bytes() == (d / "weak/3/Write.yuta").read_bytes()

    # Neither renaming a field nor changing the required outcome should
    # silently select a hard-coded solution.
    modified = strict.read_text().replace("edit(", "transfer(").replace(
        "Receipt(A),l,pack(Cells(A),v,r)", "Receipt(A),r,pack(Cells(A),l,v)")
    (d / "changed.yuta").write_text(modified)
    changed = call("yuta7", "--probe-store", "changed.yuta", "other")
    assert "Granted: spare=37 left=12 right=45" in changed
    assert "fn transfer(" in (d / "other/1/Write.yuta").read_text()

    for spec, name, labels in [
        ("Math", "Identity", ["Proof.Guarantees"]),
        ("Compose", "Compose", ["Impl.Write", "Proof.Guarantees"]),
    ]:
        call("yuta7", ROOT / f"Examples/A4/{spec}.yuta", spec)
        files = list((d / spec / "1").glob("*.yuta"))
        assert len(files) == len(labels) + 1
        assert "accepted" in call("yuta4", name, *labels, "--", *files)

    (d / "mixed.yuta").write_text(
        "Spec Mixed { fn reuse copy(many linear x: U1): U1; "
        "fn erase law(index T: U0, linear e: T): T; }")
    call("yuta7", "mixed.yuta", "mixed")
    assert "for Impl." not in (d / "mixed/1/Guarantees.yuta").read_text()

    (d / "none.yuta").write_text("Spec Open { fn erase any(index P: U0): P; }")
    assert "no solution within" in call("yuta7", "none.yuta", "none", code=3)
    assert not (d / "none").exists()

    # Only ordinary A4 source files cross into the remaining processes.
    accepted = 0
    for i in range(1, 7):
        base = d / "weak" / str(i)
        files = [base / "Write.yuta", base / "Guarantees.yuta"]
        args = ("Store", "Impl.Write", "Proof.Guarantees", "--")
        assert "accepted" in call("yuta4", *args, weak, *files)
        if files[0].read_bytes() == (d / "full/1/Write.yuta").read_bytes():
            assert "accepted" in call("yuta4", *args, strict, *files)
            accepted += 1
        else:
            assert "mismatch" in call("yuta4", *args, strict, *files, code=1)
    assert accepted == 1
    assert "contract mismatch" in call("yuta6", "pack", "weak/1", "bad", code=1)
    call("yuta6", "pack", "full/1", "package")
    (d / "full").rename(d / "offline")
    call("yuta6", "init", "state", 1, 7, 2, 12, 37)
    assert call("yuta6", "run", "package", "state", 1, 7, 2, "retry", 45).splitlines() == [
        "denied spare=45 store-v1 1 7 2 12 37",
        "granted spare=12 store-v1 1 7 3 45 37",
    ]
    assert (d / "state").read_text() == "store-v1 1 7 3 45 37\n"
    print(strong, relaxed, "Independent checks, changed contract and delivery OK", sep="\n")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        test(Path(folder))
