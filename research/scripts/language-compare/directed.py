"""Small controls and a collision in the warning path. Run from EVD."""
from pathlib import Path
import os
import subprocess
from tempfile import TemporaryDirectory
from random_test import check


def cases(folder):
    a, b, i, p = (folder / (name + ".yuta") for name in "abip")

    def guards():
        return check_lean(a, b, i, *([p] if p.exists() else []))

    # The index for 0 changes. f must not be reinterpreted at that new index.
    a.write_text("Spec S { data B { A; Z; } data N { O = 0; X = 1; } fn f(x:B):B; }")
    b.write_text("Spec S { data B { A; Z; } data N { O = 1; X = 0; } fn f(x:B):B; law l(x:B): f(x) == x; }")
    i.write_text("Impl I : S { fn cv(n:N):B { match n { O => A; X => Z; } } fn f(x) { cv(0) } }")
    assert guards() == "meant=true, alike=false"
    msg = check("compare", a, i, "--", b)
    assert "is false at x = Z" in msg and "no Impl to try" in msg, msg

    # Both g and f are open, then filled by the same Impl.
    a.write_text("Spec S { data B { A; Z; } fn g: B; fn f: B; }")
    b.write_text("Spec S { data B { A; Z; } fn g: B; fn f: B; law l: f == Z; }")
    i.write_text("Impl I : S { fn g { A } fn f { g } }")
    assert guards() == "meant=true, alike=true"
    assert check("run", a, i, "--", "S.f").strip() == "A"
    assert "is false for\nImpl" in check("compare", a, i, "--", b)

    # A Proof that operations drops can still trip the namespace guard.
    a.write_text("Spec S { data B { A; Z; } fn f: B; }")
    b.write_text("Library P { } Spec S { data B { A; Z; } fn f: B; law l: f == Z; }")
    i.write_text("Impl I : S { fn f { A } }")
    p.write_text("Proof P : S { }")
    assert guards() == "meant=true, alike=true"
    assert check(a, i, p).strip() == "checked"
    assert "A == Z" in check(b, i, codes=(1,))
    assert "no Impl to try" in check("compare", a, i, p, "--", b)
    assert "no Impl to try" not in check("compare", a, i, "--", b)
    print("number, open g, empty Proof collision: reproduced")


def check_lean(*files):
    from limit import run
    proc = run(["lean", "-j2", "-M1250", "--run", "research/LanguageCompareCheck.lean", *files],
               text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    assert proc.returncode == 0, (proc.stdout, proc.stderr)
    print(proc.stdout.strip())
    return proc.stdout.splitlines()[0]


if __name__ == "__main__":
    Path(".work").mkdir(exist_ok=True)
    os.environ["LEAN_PATH"] = str(Path("../CMN/.lake/build/lib/lean").resolve())
    os.environ["TMPDIR"] = str(Path(".work").resolve())
    m = Path("research/scripts/language-compare")
    for series, expected in [("a b i eq", "meant=true, alike=true"),
                             ("reg1 reg2 regi eq", "meant=false, alike=true"),
                             ("c d k", "meant=false, alike=false")]:
        assert check_lean(*(m / (s + ".yuta") for s in series.split())) == expected
    with TemporaryDirectory(dir=".work") as folder:
        cases(Path(folder))
