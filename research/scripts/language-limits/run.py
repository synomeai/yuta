"""Serial runner. Run from checkout root, with python3 -B."""
import os,sys,resource,time,subprocess as sp,ctypes,fcntl,tempfile
from pathlib import Path
D=Path(__file__).resolve().parent
ROOT=D.parents[2]
TMP=ROOT/'.work'
TMP.mkdir(exist_ok=True)
os.environ.update(LEAN_NUM_THREADS='2',TMPDIR=str(TMP),PYTHONDONTWRITEBYTECODE='1')
popen=sp.Popen
if sys.platform=='darwin':
    pidinfo=ctypes.CDLL('/usr/lib/libproc.dylib').proc_pidinfo
    def rss(pid):
        b=(ctypes.c_uint64*12)()
        return b[1] if pidinfo(pid,4,0,b,96)>0 else 0
else:
    def rss(pid):
        try: return int(Path(f'/proc/{pid}/statm').read_text().split()[1])*4096
        except (OSError,IndexError): return 0
def invoke(ver,args,seconds=12,mb=768,stdin=None,exe='yuta'):
    binary=(ROOT if ver in ('new','L4') else ROOT.parent/('MN' if ver=='MN' else 'WB'))/'.lake/build/bin'/exe
    def bound():
        resource.setrlimit(resource.RLIMIT_CORE,(0,0))
        resource.setrlimit(resource.RLIMIT_CPU,(seconds,seconds+1))
    with open(__file__) as lock, tempfile.TemporaryFile(dir=TMP) as inp:
        fcntl.flock(lock,fcntl.LOCK_EX)
        if stdin is not None:
            inp.write(stdin.encode() if isinstance(stdin,str) else stdin)
            inp.seek(0)
        start=time.monotonic()
        with popen([binary,*args],stdin=inp,stdout=sp.PIPE,stderr=sp.PIPE,preexec_fn=bound) as p:
            peak=0
            while True:
                peak=max(peak,rss(p.pid))
                if peak>mb<<20 or time.monotonic()-start>seconds:
                    p.kill()
                    out,err=p.communicate()
                    return 125 if peak>mb<<20 else 124,out,err,round(time.monotonic()-start,3),peak>>20
                try:
                    out,err=p.communicate(timeout=.01)
                    return p.returncode,out,err,round(time.monotonic()-start,3),peak>>20
                except sp.TimeoutExpired: pass
def pair(src,args=(),seconds=5,mb=512):
    with tempfile.TemporaryDirectory(dir=TMP) as td:
        f=Path(td)/'m.yuta'
        f.write_text(src)
        return [brief(invoke(v,['run',f,'--',*args[1:]] if args and args[0]=='--run' else [f,*args],seconds,mb),str(f)) for v in ('old','new')]
def brief(r,name=''):
    c,o,e,t,m=r
    return (c,(o+e).decode(errors='replace').replace(name,'m.yuta' if name else '').strip(),t,m)
if __name__=='__main__':
    c,o,e,t,m=invoke(sys.argv[1],sys.argv[2:],int(os.getenv('SEC',12)),int(os.getenv('MB',768)))
    sys.stdout.buffer.write(o)
    sys.stderr.buffer.write(e)
    print(f'exit={c} wall={t}s peak_sample={m}MiB',file=sys.stderr)
    sys.exit(c)
