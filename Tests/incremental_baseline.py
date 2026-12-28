"""比較元の木をこの作業場所に展開し、通常のコマンドをそのまま作る。"""
from pathlib import Path
import os
import shutil
import subprocess as sp
import tempfile

rev = "6c6974df91fa15b6986779c84a595eaf293162a4"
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
