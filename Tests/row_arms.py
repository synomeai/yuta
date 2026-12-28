"""Compare the interpreter with row batching on a non-singleton last arm."""
import json
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
bins = root / ".lake/build/bin"
files = ["Examples/Word/Word.yuta", "Examples/Word/Bytes.yuta", "Tests/Host/RowArms.yuta"]
samples = []
names = []
for f in ("reset", "stop", "keep", "untilZero", "untilMore"):
    name = "RowArms." + f
    names.append(name)
    rows = []
    for n in range(41):
        if f.startswith("until"):
            rows.extend(([x] * n, []) for x in (0, 1, 2, 255))
            if n:
                rows.extend(([x] * (n - 1) + [y], []) for x, y in ((0, 2), (2, 0)))
        else:
            rows.extend(([7] * n, [k]) for k in range(4))
    text = ""
    for bs, args in rows:
        row = "".join(f"More({x}, " for x in bs) + "End" + ")" * len(bs)
        text += "\t".join([row, *map(str, args)]) + "\n"
    answers = subprocess.check_output([bins / "yuta", "run", *files, "--", name, "-"],
                                      cwd=root, input=text, text=True, timeout=60).splitlines()
    assert len(answers) == len(rows)
    samples.extend((name, bs, args, int(ans)) for (bs, args), ans in zip(rows, answers))

(root / ".work").mkdir(exist_ok=True)
with tempfile.TemporaryDirectory(dir=root / ".work") as tmp:
    base = Path(tmp) / "arms"
    subprocess.run([bins / "yuta-wasm", base, *files, "--", *names], cwd=root, check=True, timeout=60)
    subprocess.run(["node", "Tests/Host/row-arms.mjs", base], cwd=root, check=True,
                   input=json.dumps(samples), text=True, timeout=20)
