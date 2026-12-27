"""From NN root. Confine builds, inputs and temporary files to .work."""
import ctypes,fcntl,os,resource,signal,subprocess as sp,sys,time,threading
from pathlib import Path
root=Path(__file__).resolve().parents[2]
work=root/'.work'
work.mkdir(exist_ok=True)
bin=Path.home()/'.elan/toolchains'/((root/'lean-toolchain').read_text().strip().replace('/','--').replace(':','---'))/'bin'
os.environ.update(LEAN_NUM_THREADS='2',TMPDIR=str(work),PYTHONDONTWRITEBYTECODE='1',PATH=str(bin)+':'+os.environ['PATH'])
def bounds():
    resource.setrlimit(resource.RLIMIT_CPU,(56,57))
    signal.alarm(58)
    if sys.platform!='darwin':resource.setrlimit(resource.RLIMIT_AS,(2800000000,2800000000))
if sys.platform=='darwin':
    proc=ctypes.CDLL('/usr/lib/libproc.dylib')
    def rss(pid,tree):
        a=(ctypes.c_uint64*32)()
        proc.proc_pidinfo(pid,4,0,ctypes.byref(a),ctypes.sizeof(a))
        if not tree:return a[1]
        kids=(ctypes.c_int*128)()
        n=proc.proc_listchildpids(pid,kids,ctypes.sizeof(kids))//4
        return a[1]+sum(rss(k,True) for k in kids[:max(0,n)] if k)
else:
    def rss(pid,tree):
        try:return int(Path('/proc',str(pid),'statm').read_text().split()[1])*4096
        except OSError:return 0
def cpu():
    t=resource.getrusage(resource.RUSAGE_CHILDREN)
    return t.ru_stime+t.ru_utime
def run(args,cwd=root,timeout=57,stdin=None,env=None):
    with (work/'serial').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX)
        t=cpu()
        p=sp.Popen(list(map(str,args)),cwd=cwd,env=env,text=True,stdin=sp.PIPE if stdin!=None else None,stdout=sp.PIPE,stderr=sp.PIPE,start_new_session=True,preexec_fn=bounds)
        stop=threading.Event()
        def monitor():
            end=time.monotonic()+min(timeout,57)
            while not stop.wait(.015):
                if time.monotonic()>end or rss(p.pid,Path(args[0]).name in ('lake','leanc','clang'))>2300000000:
                    try:os.killpg(p.pid,signal.SIGKILL)
                    except ProcessLookupError:pass
                    return
        m=threading.Thread(target=monitor,daemon=True);m.start()
        out,err=p.communicate(stdin);stop.set();m.join()
        return p.returncode,out,err,round(cpu()-t,5)
def exe(m):
    return ({'NN':root,'MN':root/'../MN','FN':root/'../FN','WB':root/'../WB'}.get(m,work/m))/'.lake/build/bin/yuta'
if __name__=='__main__':
    mode,*args=sys.argv[1:]
    path=exe(mode) if mode in ['NN','MN','IR','IRF','RP','WB','FN'] else mode
    rc,o,e,t=run([path,*args])
    print(o,end='');print(e,end='',file=sys.stderr);print(rc,t,file=sys.stderr)
    sys.exit(rc)
