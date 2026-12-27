"""Repeat the finite search and kernel check without importing the pending claims."""
import sys
from tempfile import TemporaryDirectory

from limit import ROOT, HERE, env, run


def definitions(filename, end):
    source = (HERE / filename).read_text()
    return source[source.index("namespace OneRule2"):source.index(end)]


if __name__ == "__main__":
    if definitions("Claims2.lean", "/-- 6.") != definitions("Counterexample2.lean", "namespace Counterexample"):
        raise RuntimeError("Claims2 and Counterexample2 use different definitions")
    work = ROOT / ".work"
    work.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=work) as tmp:
        env["TMPDIR"] = tmp
        run([sys.executable, "-B", HERE / "search2.py"]).check_returncode()
        run(["lean", "-j2", "-M1600", HERE / "Counterexample2.lean"]).check_returncode()
