"""Run from OL. Build only a temporary olean under research/OneRule."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import sys

from limit import HERE, ROOT, env, run

def checked(*cmd):
    run(list(cmd)).check_returncode()

def compare():
    # Every original declaration, including all five theorem signatures.
    original = (HERE/"Claims.lean").read_text()
    proved = (HERE/"Proofs.lean").read_text()
    for decl in re.split(r"\n\n+", original[original.index("namespace OneRule"):]):
        statement = decl.split(":= sorry")[0].strip()
        assert statement in proved, statement

if __name__ == "__main__":
    compare()
    lean = ["lean","-j2","-M1600"]
    checked(sys.executable,"-B",HERE/"finite.py")
    with TemporaryDirectory(dir=HERE) as tmp:
        env["LEAN_PATH"] = tmp + os.pathsep + str(ROOT/".lake/build/lib/lean")
        out = Path(tmp)/"research/OneRule/Proofs.olean"
        out.parent.mkdir(parents=True)
        checked(*lean,"-R",ROOT,"-o",out,HERE/"Proofs.lean")
        checked(*lean,HERE/"Boundary.lean")
        checked(*lean,"--run",HERE/"Search.lean")
    # Each yuta call has its own limit.
    from probe import main
    main()
