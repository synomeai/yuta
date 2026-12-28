"""Run from OL. Build only a temporary olean for the proofs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import sys

from limit import HERE, ROOT, env, run

def checked(*cmd):
    run(list(cmd)).check_returncode()

if __name__ == "__main__":
    lean = ["lean","-j2","-M1600"]
    checked(sys.executable,"-B",HERE/"finite.py")
    with TemporaryDirectory(dir=HERE) as tmp:
        env["LEAN_PATH"] = tmp + os.pathsep + str(ROOT/".lake/build/lib/lean")
        out = Path(tmp)/"research/ExchangeRelationProofs.olean"
        out.parent.mkdir(parents=True)
        checked(*lean,"-R",ROOT,"-o",out,ROOT/"research/ExchangeRelationProofs.lean")
        checked(*lean,ROOT/"research/ExchangeRelationBoundary.lean")
        checked(*lean,"--run",ROOT/"research/ExchangeRelationSearch.lean")
    # Each yuta call has its own limit.
    from probe import main
    main()
