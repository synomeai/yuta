"""Run a command with a deadline and a sampled process-group RSS limit (MiB)."""
import ctypes
import os
import signal
import subprocess
import sys
import time
from pathlib import Path


def group_rss(group):
    if sys.platform == "darwin":
        lib = ctypes.CDLL("/usr/lib/libproc.dylib")
        pids = (ctypes.c_int * 4096)()
        count = lib.proc_listpids(2, group, pids, ctypes.sizeof(pids))
        if count < 0 or count >= ctypes.sizeof(pids):
            raise RuntimeError("cannot enumerate process group")
        info = (ctypes.c_uint64 * 12)()
        return sum(info[1] for pid in pids[:count // 4]
                   if lib.proc_pidinfo(pid, 4, 0, info, ctypes.sizeof(info)) == ctypes.sizeof(info))
    size = 0
    for p in Path("/proc").glob("[0-9]*"):
        try:
            if os.getpgid(int(p.name)) == group:
                size += int((p / "statm").read_text().split()[1]) * os.sysconf("SC_PAGE_SIZE")
        except (ProcessLookupError, FileNotFoundError, PermissionError):
            pass
    return size


def main():
    seconds, mib, *command = sys.argv[1:]
    stop = time.monotonic() + float(seconds)
    cap = int(mib) * 1024 ** 2
    if group_rss(os.getpgrp()) == 0:
        raise RuntimeError("RSS unavailable")
    p = subprocess.Popen(command, start_new_session=True, env={**os.environ, "LEAN_NUM_THREADS": "2"})
    try:
        while p.poll() is None:
            if time.monotonic() > stop or group_rss(p.pid) > cap:
                print("time or RSS limit reached", file=sys.stderr)
                return 124
            time.sleep(0.05)
        return p.returncode
    finally:
        if p.poll() is None:
            os.killpg(p.pid, signal.SIGKILL)
            p.wait()


if __name__ == "__main__":
    sys.exit(main())
