"""Fail when a Lean file outside experiments/ imports an experiment."""

import re
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
names = subprocess.run(
    ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "*.lean"],
    cwd=root, capture_output=True, text=True, check=True).stdout.split("\0")
line = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?.*\bexperiments\.", re.M)

bad = [name for name in names
       if name and not name.startswith("experiments/") and (root / name).exists()
       and line.search((root / name).read_text(encoding="utf-8"))]
for name in bad:
    print(f"{name} imports an experiment")
sys.exit(1 if bad else 0)
