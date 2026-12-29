"""Chains of laws and the order of mutually recursive declarations."""
import pathlib
import subprocess
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
BIN = ROOT / ".lake/build/bin/yuta"

CHAIN = """Spec Chain {
  data Nat { Z; S(Nat); }
  fn add(a: Nat, b: Nat): Nat { match a { Z => b; S(k) => S(add(k, b)); } }
} Proof ByChain : Chain {
  law l0(a: Nat): add(a, Z) == a { match a { Z => refl; S(k) => rewrite l0(k); refl; } }
"""
PAIR = """  fn even(n: N): B { match n { Z => T; S(k) => odd(k); } }
  fn odd(n: N): B { match n { Z => F; S(k) => even(k); } }
"""
TRIPLE = """  fn red(n: N): B { match n { Z => T; S(k) => green(k); } }
  fn green(n: N): B { match n { Z => F; S(k) => blue(k); } }
  fn blue(n: N): B { match n { Z => F; S(k) => red(k); } }
"""
BASE = """Spec Cycle {
  data N { Z; S(N); }
  data B { T; F; }
"""


def check(path, source, error=None):
    path.write_text(source)
    p = subprocess.run([BIN, path], capture_output=True, text=True, timeout=6)
    expected = (0, "checked\n", "") if error is None else (1, "", f"{path}:{error}\n")
    assert (p.returncode, p.stdout, p.stderr) == expected, (source[:400], p)


with tempfile.TemporaryDirectory() as folder:
    path = pathlib.Path(folder) / "Chain.yuta"
    check(path, CHAIN + "".join(
        f"  law l{i}(a: Nat): add(a, Z) == a {{ rewrite l{i-1}(a); refl }}\n"
        for i in range(1, 300)) + "}\n")
    path = path.with_name("Cycle.yuta")
    for group in (PAIR, TRIPLE, PAIR + TRIPLE, PAIR + TRIPLE.replace("Z => F", "Z => even(Z)")):
        check(path, BASE + group + "}\n")
    check(path, BASE + TRIPLE.replace("Z => F", "Z => Z", 1) + "}\n",
          "5:38: Z is not a constructor of B\n    n = Z: N\n  ⊢ B\n1 wrong, 0 waiting for them")
