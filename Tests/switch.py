"""Compare Meaning, run and the emitted module. First build yuta-wasm."""
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
(root / ".work").mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=root / ".work") as tmp:
    base = Path(tmp) / "switch"
    subprocess.run([root / ".lake/build/bin/yuta-wasm", base, "Tests/Host/Switch.yuta",
                    "--", "Switch.two", "Switch.three"], cwd=root, check=True, timeout=30)
    lines = subprocess.check_output(["lake", "env", "lean", "-M", "1800", "--run", "Tests/Switch.lean", base.with_suffix(".raw")],
                                    cwd=root, text=True, timeout=45)
    subprocess.run(["node", "Tests/Host/switch.mjs", base], cwd=root, input=lines,
                   text=True, check=True, timeout=15)
