"""Count emitted warnings in the CLI tests, with their programs unchanged."""
from common import *
import runpy,traceback,concurrent.futures
pool=concurrent.futures.ThreadPoolExecutor
concurrent.futures.ThreadPoolExecutor=lambda *a,**kw:pool(1)
def invoke(args,**kw):
    global calls,yes,no
    rc,o,e,t=run(args,cwd=kw.get('cwd',work/'IR'),stdin=kw.get('input'))
    if rc<0:raise RuntimeError((args[:3],rc))
    calls+=1
    n=(o+e).count('this rewrite leaves the goal as it is:')
    if n:
        print(test,calls,rc,n,[str(a).split('/')[-1] for a in args[1:6]],flush=True)
        if rc: no+=n
        else:yes+=n
    return sp.CompletedProcess(args,rc,o,e)
sp.run=invoke
for test in sys.argv[1:] or ['one_limits','search','spec_parts','one']:
    calls=yes=no=0
    sys.argv=[str(work/'IR/Tests'/(test+'.py'))]
    try:runpy.run_path(sys.argv[0],run_name='__main__')
    except Exception:traceback.print_exc()
    print('counts',test,calls,yes,no,flush=True)
