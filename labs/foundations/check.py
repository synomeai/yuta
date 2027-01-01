"""Run the finite models and the current Lean dependency checks."""
import argparse
from pathlib import Path
import subprocess
import sys

BASE = Path(__file__).resolve().parent
ROOT = BASE.parents[1]


def run(*args):
    subprocess.run(args, cwd=ROOT, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", nargs="?", default="all", choices=["all", "index", "lean", "python"])
    mode = parser.parse_args().mode
    if mode in ("all", "index"):
        run(sys.executable, "Tests/layers.py")
    if mode in ("all", "lean"):
        run("lake", "build", "Yuta")
        run("lake", "env", "lean", "--run", "Tests/Independent.lean")
    if mode in ("all", "python"):
        if not __debug__:
            raise SystemExit("Python assertions must be enabled")
        for path in sorted((BASE / "experiments").glob("*.py")):
            run(sys.executable, "-B", path)
