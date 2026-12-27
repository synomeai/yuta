"""Run one command with time and memory limits, including on macOS."""
import ctypes
import os
import resource
import subprocess
import sys
import time

def run(cmd, **kwargs):
    data = kwargs.pop('input', None)
    if data is not None:
        kwargs['stdin'] = subprocess.PIPE
    size = 1536 * 1024**2
    def limits():
        resource.setrlimit(resource.RLIMIT_CPU, (35, 35))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        if sys.platform != 'darwin':
            resource.setrlimit(resource.RLIMIT_AS, (size, size))
    if sys.platform == 'darwin':
        info = ctypes.CDLL('/usr/lib/libproc.dylib').proc_pidinfo
        buf = (ctypes.c_uint64 * 16)()
    with subprocess.Popen(cmd, preexec_fn=limits, env=dict(os.environ, LEAN_NUM_THREADS='2'),
                          **kwargs) as child:
        deadline = time.monotonic() + 50
        while True:
            try:
                out, err = child.communicate(input=data, timeout=0.025)
                return subprocess.CompletedProcess(cmd, child.returncode, out, err)
            except subprocess.TimeoutExpired:
                data = None
                if time.monotonic() > deadline or (sys.platform == 'darwin' and
                        info(child.pid, 4, 0, buf, 128) > 0 and buf[1] > size):
                    child.kill()
                    raise RuntimeError(f'time or RSS limit: {cmd}')
if __name__ == '__main__':
    sys.exit(run(sys.argv[1:]).returncode)
