"""比較元の木をこの作業場所に展開し、通常のコマンドをそのまま作る。"""
from pathlib import Path
import os
import shutil
import subprocess as sp
import tempfile

rev = "847a632ef0eafaacff4974c9b5dadac4d1c0e65b"
out = Path(".work/bench")
out.mkdir(parents=True, exist_ok=True)
binary = out / ("yuta-" + rev)
if not binary.exists():
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        with sp.Popen(["git", "archive", rev], stdout=sp.PIPE) as src:
            sp.run(["tar", "-x", "-C", tmp], stdin=src.stdout, check=True)
            assert src.wait() == 0
        if Path(".lake").exists():
            args = ["cp", "-cR"] if os.uname().sysname == "Darwin" else ["cp", "-R", "--reflink=auto"]
            sp.run([*args, ".lake", tmp], check=True)
        sp.run(["lake", "build"], cwd=tmp, env=dict(os.environ, LEAN_NUM_THREADS="1"), check=True)
        shutil.copy2(Path(tmp)/".lake/build/bin/yuta", binary)
print(binary)
