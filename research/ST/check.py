"""Production CLI regressions. Does not implement or interpret the Lean candidate."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[2]
cli = root / ".lake/build/bin/yuta-old"
ex = root / "Examples"


def expect(cmd, want):
    p = run([cli, *cmd], cwd=root, capture_output=True, text=True, check=True)
    if p.stdout.strip() != want:
        raise RuntimeError((cmd, p.stdout, want))
    print(want)


with TemporaryDirectory() as tmp:
    nat = Path(tmp) / "Natural.yuta"
    spec = (ex / "B61/NatSpec.yuta").read_text().split("  law")[0]
    nat.write_text(spec + "}\n" + (ex / "B61/NatFold.yuta").read_text())
    expect(["run", nat, "Succ(Succ(Zero))"], "Succ(Succ(Zero))")
expect(["verify", ex / "Data/List/Spec.yuta", ex / "B61/List.yuta",
        "--run", "swapFirst", "Cons(On,Cons(Off,Nil))"], "Cons(Off, Cons(On, Nil))")
expect(["verify", ex / "B60/Spec.yuta", ex / "B61/Impl.yuta"],
       "verified Spec.RingTwo Impl.Slots")
run(["python3", "research/B62/check.py"], cwd=root, check=True)
