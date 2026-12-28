"""Check the foundations notebooks from a yuta-next checkout. Python 3.10+."""
import argparse
from pathlib import Path
import subprocess
import sys

BASE = Path(__file__).resolve().parent
ROOT = BASE.parents[2]
INDEX = ROOT / "research/EarlyFoundations.md"

def experiments_in():
    return sorted(BASE.glob("yuta_*.py"))

def inventory():
    index = INDEX.read_text()
    for f in experiments_in():
        if f"({f.relative_to(INDEX.parent)})" not in index:
            raise SystemExit(f"Unindexed file: {f}")
    print("Index OK", flush=True)

def run(*cmd):
    print("+", *cmd, flush=True)
    subprocess.run(cmd, cwd=ROOT, check=True)

def experiments():
    if not __debug__:
        raise SystemExit("Python assertions must be enabled")
    files = experiments_in()
    for path in files:
        run(sys.executable,"-B",path)
    print(f"Ran {len(files)} experiments")

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", nargs="?", default="all", choices=["all","index","python"])
    args=parser.parse_args()
    if args.mode in ("index","all"):
        inventory()
    if args.mode in ("python","all"):
        experiments()
