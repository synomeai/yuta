"""Exercise the three single-variable resource probes through Surface."""
from pathlib import Path
import subprocess
import tempfile

EXE = Path(__file__).resolve().parents[3] / ".lake/build/bin/yuta"
EXPECTED = {"index": "100", "once": "010", "erase": "001", "reuse": "111", "ghost": "101"}

with tempfile.TemporaryDirectory() as directory:
    source = Path(directory) / "trial.yuta"
    for mode, expected in EXPECTED.items():
        for args, bit in zip(("Z, Z", "Z, x", "x, Z"), expected):
            source.write_text(f"""Library Trial {{
  data Bit {{ Z; O; }}
  data Out {{ Make(erase Bit, once Bit); }}
  fn test({mode} x: Bit): Out {{ Make({args}) }}
}}
""", encoding="utf-8")
            run = subprocess.run([EXE, source], text=True, capture_output=True, timeout=20)
            output = run.stdout + run.stderr
            accepted = run.returncode == 0 and output.strip() == "checked"
            rejected = run.returncode == 1 and "does not use every value as declared" in output
            if not (accepted if bit == "1" else rejected):
                raise SystemExit(f"{mode} {args}: expected {bit}, got {run.returncode} {output}")
print("Surface: 15 resource probes passed")
