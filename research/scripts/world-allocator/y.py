"""Run a single yuta with wall time and sampled RSS limits on macOS."""
import ctypes
import os
import subprocess
import sys
import time
from pathlib import Path

root = Path(__file__).resolve().parents[3]
work = root / ".work"
work.mkdir(exist_ok=True)
env = dict(os.environ, LEAN_NUM_THREADS="2", TMPDIR=str(work))
lib = ctypes.CDLL("/usr/lib/libproc.dylib", use_errno=True)
# PROC_PIDTASKINFO begins with virtual size and resident size in bytes.
task = (ctypes.c_uint64 * 12)()
with subprocess.Popen([root / ".lake/build/bin/yuta", *sys.argv[1:]], env=env) as proc:
    deadline = time.monotonic() + 90
    try:
        while proc.poll() is None:
            count = lib.proc_pidinfo(proc.pid, 4, 0, task, ctypes.sizeof(task))
            if count != ctypes.sizeof(task):
                error = ctypes.get_errno()
                try:
                    proc.wait(timeout=.2)
                    break
                except subprocess.TimeoutExpired:
                    raise OSError(error, "cannot monitor yuta")
            if time.monotonic() > deadline or task[1] > 2 * 1024**3:
                raise SystemExit("yuta exceeded 90 s or 2 GiB RSS")
            time.sleep(.08)
    finally:
        if proc.poll() is None:
            proc.kill()
    sys.exit(proc.returncode)
