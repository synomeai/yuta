"""Darwin rusage_info_v2, child RSS in bytes. Run from CHO."""
import os,subprocess,sys,ctypes as c,time,signal
from pathlib import Path
tmp=Path('.work/review').resolve()
tmp.mkdir(parents=True,exist_ok=True)
os.environ.update(LEAN_NUM_THREADS='2',TMPDIR=str(tmp),PYTHONDONTWRITEBYTECODE='1')
lib=c.CDLL(None)
def rss(pid):
    a=(c.c_uint64*64)()
    if lib.proc_pid_rusage(pid,2,a): return 0
    ids=(c.c_int*256)()
    n=lib.proc_listchildpids(pid,ids,c.sizeof(ids))
    return a[8]+sum(rss(x) for x in ids[:max(0,n)//4] if x>0)
def run(*args,timeout=20,capture=True):
    with subprocess.Popen(args,stdin=subprocess.DEVNULL,stdout=subprocess.PIPE if capture else None,
            stderr=subprocess.PIPE if capture else None,text=True,start_new_session=True) as p:
        end=time.monotonic()+timeout
        while True:
            try:
                out,err=p.communicate(timeout=.1)
                return p.returncode,((out or '')+(err or '')).strip()
            except subprocess.TimeoutExpired:
                if rss(p.pid)>4*1024**3 or time.monotonic()>end:
                    os.killpg(p.pid,signal.SIGKILL)
                    raise RuntimeError(args)
if __name__=='__main__':
    sys.exit(run(*sys.argv[1:],timeout=700,capture=False)[0])
