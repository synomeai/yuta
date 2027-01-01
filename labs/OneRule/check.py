"""Run from OL. Build temporary oleans under labs/OneRule."""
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
        out = Path(tmp)/"Yuta"
        out.mkdir(parents=True)
        for module in ("Versioned", "Claims3", "Proofs"):
            checked(*lean, "-R", ROOT, "-o", out/f"Lab_OneRule_{module}.olean", ROOT/"Yuta"/f"Lab_OneRule_{module}.lean")
        checked(*lean,ROOT/"Yuta"/"Lab_OneRule_Boundary.lean")
        checked(*lean,"--run",ROOT/"Yuta"/"Lab_OneRule_Search.lean")
    # Each yuta call has its own limit.
    from probe import main
    main()
