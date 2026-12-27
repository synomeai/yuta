"""One local yuta invocation, bounded by wall time and resident memory."""
import ctypes
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
EX = HERE.parents[1] / 'Examples'
WORK = EX.parent / '.work'
YUTA = Path(os.environ.get('YUTA', EX.parent / '.lake/build/bin/yuta')).resolve()
LIMIT = 2 << 30

if sys.platform == 'darwin':
    info = ctypes.CDLL('/usr/lib/libproc.dylib').proc_pidinfo

    def resident(pid):
        # PROC_PIDTASKINFO starts with virtual_size and resident_size.
        buf = (ctypes.c_uint64 * 12)()
        if info(pid, 4, 0, buf, ctypes.sizeof(buf)) != ctypes.sizeof(buf):
            return None
        return buf[1]
else:
    def resident(pid):
        try:
            pages = Path(f'/proc/{pid}/statm').read_text().split()
            return int(pages[1]) * os.sysconf('SC_PAGE_SIZE')
        except FileNotFoundError:
            return None


def run(args, data=None, seconds=60):
    WORK.mkdir(exist_ok=True)
    start = time.monotonic()
    with subprocess.Popen([YUTA, *args], cwd=EX, env=dict(os.environ, LEAN_NUM_THREADS='2', TMPDIR=str(WORK)),
                          text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE) as proc:
        try:
            while True:
                left = seconds - (time.monotonic() - start)
                if left <= 0:
                    raise subprocess.TimeoutExpired(args, seconds)
                try:
                    out, err = proc.communicate(data, timeout=min(0.1, left))
                    return subprocess.CompletedProcess(args, proc.returncode, out, err)
                except subprocess.TimeoutExpired:
                    data = None
                    size = resident(proc.pid)
                    if size is None and proc.poll() is None:
                        try:
                            proc.wait(timeout=0.05)
                        except subprocess.TimeoutExpired:
                            raise RuntimeError('could not measure yuta memory') from None
                    if size and size > LIMIT:
                        raise MemoryError('yuta exceeded 2 GiB RSS') from None
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()


if __name__ == '__main__':
    result = run(sys.argv[1:])
    print(result.stdout, end='')
    print(result.stderr, end='', file=sys.stderr)
    sys.exit(result.returncode)
