"""B1 black-box tests. Run after lake build yuta-old."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import copytree

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / ".lake/build/bin/yuta-old"


def test(home):
    for name in ("A6", "B0", "B1"):
        copytree(ROOT / "Examples" / name, home / name)
    base = home / "B1"

    def call(cmd, project, *args, error=None):
        p = run([CLI, cmd, base / (project + ".yutap"), *map(str, args)],
                text=True, capture_output=True, cwd=home)
        if error:
            assert p.returncode == 1 and error in p.stderr and not p.stdout, (p, error)
        else:
            assert p.returncode == 0 and not p.stderr, p
        return p.stdout.strip()

    for name in ("flip", "restore", "cells", "rotate"):
        assert call("check", name).startswith("checked ")
        assert call("build", name).startswith("built ")
    for a, b in [(0, 255), (17, 17), (255, 0)]:
        assert call("run", "flip", a, b) == f"({b}, {a})"
        assert call("run", "restore", a, b) == f"({a}, {b})"
    assert call("run", "rotate", 1, 2, 3) == "(2, (3, 1))"
    for ticket in (0, 255):
        assert call("run", "cells", ticket, 45, 12, 37) == "(_, (12, (45, 37)))"
    call("run", "cells", "bad", 45, 12, 37, error="invalid byte #1")
    call("run", "flip", 0, 256, error="outside 0..255")
    call("run", "flip", -1, 0, error="invalid byte #1")
    call("run", "flip", 1, error="missing byte #2")
    call("run", "flip", 1, 2, 3, error="unexpected byte #3")

    def edit(name, old, new):
        text = (base / (name + ".yutap")).read_text()
        assert old in text
        (base / "alt.yutap").write_text(text.replace(old, new))

    edit("cells", "Granted", "Denied")
    assert call("run", "alt", 1, 45, 12, 37) == "(_, (45, (12, 37)))"
    edit("cells", "Granted", "Reply")
    call("build", "alt", error="mismatch")
    edit("cells", "erased", "input")
    call("build", "alt", error="wrong mode")
    edit("restore", " Impl.Rebuild Proof.RebuildLaw", "")
    (home / "B0/Rebuild.yuta").write_text("")
    assert "requires Spec.Flip" in call("check", "alt")
    for cmd in ("run", "build"):
        call(cmd, "alt", error="unresolved Spec.Flip")
    edit("flip", " Impl.Direct Proof.DirectLaw", "")
    assert call("check", "alt").startswith("open Spec.Flip")
    call("run", "alt", error="unresolved")
    edit("flip", "entry flip", "entry law")
    call("build", "alt", error="erased entry")
    edit("flip", "entry flip", "entry foo")
    call("run", "alt", error="alt.yutap:4:1: foo")
    edit("flip", "byte input", "input input")
    call("build", "alt", error="wrong mode")
    edit("flip", "byte input", "byte byte")
    call("build", "alt", error="byte expects")
    edit("flip", "entry flip byte input", "entry flip byte input\nentry flip byte input")
    call("check", "alt", error="alt.yutap:5:1: duplicate")
    edit("rotate", "rotate byte input", "keep byte input")
    assert call("run", "alt", 8) == "8"
    # A fresh project with all names changed, no embedded examples.
    (base / "new.yuta").write_text("""Spec S {
      fn reuse id(many index T: U0, linear datum: T): T;
    }
    Impl Local : Spec.S { fn id(T,datum) { datum } }""")
    (base / "alt.yutap").write_text("source new.yuta\ntarget S Impl.Local\nentry id byte input")
    assert call("run", "alt", 99) == "99"
    # A linear sibling cannot be silently discarded by selecting id.
    (base / "new.yuta").write_text("""Spec S {
      fn reuse id(many index T: U0, linear datum: T): T;
      fn linear other(index T: U0, linear datum: T): T;
    }
    Impl Local : Spec.S {
      fn id(T,datum) { datum }
      fn other(T,datum) { datum }
    }""")
    call("build", "alt", error="unused linear export")
    (base / "new.yuta").write_text("""Spec S {
      fn Hidden(index T: U0): U0 = sig erase linear x: T. T;
      fn reuse id(many index T: U0, linear datum: Hidden(T)): Hidden(T);
    }
    Impl Local : Spec.S { fn id(T,datum) { datum } }""")
    call("run", "alt", 7, error="hidden input field")
    (base / "new.yuta").write_text("Spec S {\n  fn ???\n}")
    call("check", "alt", error="new.yuta:2:")


if __name__ == "__main__":
    with TemporaryDirectory() as d:
        test(Path(d))
    print("B1: open/closed projects, input shapes, erased data, selectors, diagnostics OK")
