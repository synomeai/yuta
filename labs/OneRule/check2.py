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
        run(["lake", "build", "Yuta.Lab_OneRule_Counterexample2"]).check_returncode()
