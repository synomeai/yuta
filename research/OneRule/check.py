"""Run from OL. Build temporary oleans under research/OneRule."""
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
        out = Path(tmp)/"research/OneRule"
        out.mkdir(parents=True)
        for module in ("Versioned", "Claims3", "Proofs"):
            checked(*lean, "-R", ROOT, "-o", out/f"{module}.olean", HERE/f"{module}.lean")
        checked(*lean,HERE/"Boundary.lean")
        checked(*lean,"--run",HERE/"Search.lean")
    # Each yuta call has its own limit.
    from probe import main
    main()
