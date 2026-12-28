"""Repeat the finite search and kernel check."""
import sys
from tempfile import TemporaryDirectory

from limit import ROOT, HERE, env, run


if __name__ == "__main__":
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=work) as tmp:
        env["TMPDIR"] = tmp
        run([sys.executable, "-B", HERE / "search2.py"]).check_returncode()
        run(["lean", "-j2", "-M1600", ROOT / "research/ExchangeRelationCounterexample.lean"]).check_returncode()
