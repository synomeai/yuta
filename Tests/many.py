"""Large constructor tags with both immediate and allocated values."""
import pathlib
import subprocess


def check(root, tmp):
    ROOT = root
    BIN = ROOT / ".lake/build/bin"
    failed = 0
    # The old fixed boundary misread C1024 as a pointer. In go(0, 1) the
    # previous Pair occupied address 1072, exactly the number returned next.
    base = pathlib.Path(tmp) / "many"
    source = base.with_suffix(".yuta")
    tags = " ".join(f"C{i};" for i in range(1100))
    source.write_text("""Library Many {
  data Bit { 0; 1; }
  data D { """ + tags + """ Pair(D, D); }
  data L { E; K(Bit, L); }
  fn last(l: L, d: D): D {
    match l { E => d; K(b, r) => last(r, match b { 0 => Pair(d, d); 1 => C1072; }); }
  }
  fn is(d: D): Bit { match d { Pair(x, y) => 1; _ => 0; } }
  fn go(a: Bit, b: Bit): Bit { is(last(K(a, K(b, E)), C1)) }
}
""")
    subprocess.run([BIN / "yuta-wasm", base, source, "--", "Many.is", "Many.go", "Many.last"], check=True)
    failed += subprocess.run(["node", ROOT / "Tests/Host/many.mjs", base]).returncode
    return failed
