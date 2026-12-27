# same verdict and time for every test program and example, main against the branch
import importlib.util,subprocess,sys,time,pathlib,tempfile,re,io,contextlib,concurrent.futures as cf
H=pathlib.Path.home()/'w'; A=str(H/'o/.lake/build/bin/yuta'); C=str(H/'y/.lake/build/bin/yuta')
sp=importlib.util.spec_from_file_location('l',H/'y/Tests/one_limits.py'); m=importlib.util.module_from_spec(sp)
try: sp.loader.exec_module(m)
except AssertionError as e: print('ASSERT',str(e)[:500])
progs=[(c[0],c[1]) for c in m.ACCEPTED+m.REFUSED]
def go(j):
    n,args=j; r=[]
    for b in (A,C):
        t=time.time(); p=subprocess.run([b]+args,capture_output=True,text=True,timeout=300); r.append((p.returncode,(p.stdout+p.stderr).strip(),time.time()-t))
    return n,r
d=pathlib.Path(tempfile.mkdtemp()); jobs=[]
for i,(n,s) in enumerate(progs):
    f=d/f'{i}.yuta'; f.write_text(s if s.startswith(('Spec','Library')) else 'Library M {\n%s\n%s\n}'%(m.BASE,s)); jobs.append((n,[str(f)]))
for f in sorted((H/'y/Examples').glob('*.yuta')): jobs.append((f.name,[str(f)]))
for q in sorted((H/'y/Examples').iterdir()):
    if q.is_dir() and (q/'Spec.yuta').exists():
        for f in sorted(q.glob('*.yuta')):
            jobs.append((f'{q.name}/{f.name}',[str(q/'Spec.yuta')]+([str(f)] if f.name!='Spec.yuta' else [])))
with cf.ThreadPoolExecutor(4) as e: res=list(e.map(go,jobs))
print(len(res),'programs')
for n,(a,b) in res:
    if a[0]!=b[0]: print('CODE',n,a[0],b[0],a[1][:90].replace('\n',' '),'|',b[1][:90].replace('\n',' '))
    elif a[1]!=b[1]: print('TEXT',n,'|',a[1][:200].replace('\n',' '),'|',b[1][:200].replace('\n',' '))
print('seconds',sum(a[2] for _,(a,b) in res),sum(b[2] for _,(a,b) in res))
