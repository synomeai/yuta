"""Run one child, with wall, CPU and resident memory budgets (macOS)."""
import ctypes
import os
import resource
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
env = dict(os.environ, LEAN_NUM_THREADS="2", LEAN_PATH=str(HERE) + os.pathsep + str(ROOT / ".lake/build/lib/lean"),
           TMPDIR=str(HERE), PYTHONDONTWRITEBYTECODE="1")


def run(cmd, **kwargs):
    def limits():
        resource.setrlimit(resource.RLIMIT_CPU, (60, 60))
        if sys.platform != "darwin":
            resource.setrlimit(resource.RLIMIT_AS, (2 << 30, 2 << 30))

    if sys.platform == "darwin":
        info = ctypes.CDLL("/usr/lib/libproc.dylib").proc_pidinfo
        buf = (ctypes.c_uint64 * 12)()  # proc_taskinfo starts with virtual, resident
    start = time.monotonic()
    data = kwargs.pop("input", None)
    with subprocess.Popen(cmd, cwd=ROOT, env=env, preexec_fn=limits,
                          stdin=subprocess.PIPE if data is not None else None, **kwargs) as p:
        try:
            while True:
                try:
                    out, err = p.communicate(data, timeout=0.05)
                    return subprocess.CompletedProcess(cmd, p.returncode, out, err)
                except subprocess.TimeoutExpired:
                    data = None
                if time.monotonic() - start > 90:
                    raise TimeoutError(cmd)
                if sys.platform == "darwin" and p.poll() is None:
                    size = info(p.pid, 4, 0, buf, ctypes.sizeof(buf))
                    if not size:
                        p.wait(timeout=0.5)
                    elif buf[1] > 2 << 30:
                        raise MemoryError((size, buf[1], cmd))
        finally:
            if p.poll() is None:
                p.kill()


if __name__ == "__main__":
    sys.exit(run(sys.argv[1:]).returncode)
