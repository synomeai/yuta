"""Serialize Lean subprocesses even when Lake schedules independent jobs."""
from run import *
import signal
tool=Path.home()/'.elan/toolchains/leanprover--lean4---v4.37.1'
if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir=TMP) as tmp:
        sysroot=Path(tmp)
        for name in ['src','include','lib','share']: (sysroot/name).symlink_to(tool/name)
        (sysroot/'bin').mkdir()
        for x in (tool/'bin').iterdir():
            if x.name!='lean': (sysroot/'bin'/x.name).symlink_to(x)
        wrapper=sysroot/'bin/lean'
        wrapper.write_text(f"""#!{sys.executable} -B
import sys
sys.path.insert(0,{str(D)!r})
from run import *
code,out,err,*_=invoke('new',sys.argv[1:],180,2304,exe={str(tool/'bin/lean')!r})
sys.stdout.buffer.write(out)
sys.stderr.buffer.write(err)
sys.exit(code)
""")
        wrapper.chmod(0o755)
        os.environ.update(LAKE_OVERRIDE_LEAN='true',LEAN_SYSROOT=tmp)
        def limit():
            resource.setrlimit(resource.RLIMIT_CPU,(600,601))
            resource.setrlimit(resource.RLIMIT_CORE,(0,0))
        start=time.monotonic()
        with popen([tool/'bin/lake','build','yuta'],preexec_fn=limit,start_new_session=True) as p:
            while p.poll() is None:
                if rss(p.pid)>2304<<20 or time.monotonic()-start>600:
                    os.killpg(p.pid,signal.SIGKILL)
                    sys.exit(124)
                time.sleep(.05)
            sys.exit(p.returncode)
