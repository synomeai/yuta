"""Give the programs of `one.py` and `one_limits.py` to both checkers (UK-H26).

    lake build yuta one-kernels
    python3 labs/tests/one_kernels.py CHANGES SEED [skip=CONDITION] [columns]

Each program that `yuta` accepts is one process with its own output. With
CHANGES = 0 nothing is changed. The linked proofs of one parser take most of
the time, with either checker; a program that needs more than LIMIT seconds is reported as
unfinished. `skip` leaves one condition out of M1, and must be noticed.
"""
import concurrent.futures
import pathlib
import runpy
import subprocess
import sys
import tempfile
import threading

HERE = pathlib.Path(__file__).resolve().parents[2] / "Tests"
LIMIT = 1800
# `columns` compares the checker for the new declarations instead (UK-H27).
COLUMNS = "columns" in sys.argv
ARGS = [x for x in sys.argv[1:] if x != "columns"]
BIN = HERE.parent / ".lake/build/bin" / ("column-kernels" if COLUMNS else "one-kernels")
sys.path.insert(0, str(HERE))
real, lock, programs = subprocess.run, threading.Lock(), {}


def record(cmd, *args, **kw):
    p = real(cmd, *args, **kw)
    if str(cmd[0]).endswith("bin/yuta") and p.returncode == 0:
        files = [str(x) for x in cmd[1:]]
        if files[0] in ("fill", "exchange", "compare", "--help"):
            return p
        if files[0] == "--closed":
            files = files[1:]
        if "--" in files:
            files = files[:files.index("--")]
        base = pathlib.Path(kw.get("cwd", "."))
        with lock:
            programs[tuple((base / f).read_text() for f in files)] = None
    return p


subprocess.run = record
for name in ("one.py", "one_limits.py"):
    runpy.run_path(str(HERE / name), run_name="__main__")
subprocess.run = real

with tempfile.TemporaryDirectory() as d:
    def compare(job):
        i, texts = job
        here = pathlib.Path(d) / f"{i:03}"
        here.mkdir()
        for j, text in enumerate(texts):
            (here / f"{j:02}.yuta").write_text(text)
        try:
            p = real([BIN, *ARGS, here], capture_output=True, text=True, timeout=LIMIT)
        except subprocess.TimeoutExpired:
            return texts[0].splitlines()[0], None
        assert p.returncode == 0, p.stderr
        return texts[0].splitlines()[0], p.stdout

    splits, unfinished = 0, []
    with concurrent.futures.ThreadPoolExecutor(4) as pool:
        for job in concurrent.futures.as_completed([pool.submit(compare, x) for x in enumerate(programs)]):
            title, out = job.result()
            if out is None:
                unfinished.append(title)
                continue
            # M1 has no unknown constants and no uncounted laws, so whole
            # environments with them are apart from real differences.
            bad = [x for x in out.splitlines() if x.startswith("SPLIT") and (COLUMNS or not ("whole" in x and ("unknowns" in x or "laws" in x)))]
            splits += len(bad)
            print(out, end="", flush=True)
print(f"{len(programs)} programs, {splits} differences, unfinished: {unfinished}")
sys.exit(splits > 0)
