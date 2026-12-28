import sys, os, json
from pathlib import Path
sys.path.insert(0,'research/scripts/language-speed')
import bench
w=bench.work=Path('.work/review')
w.mkdir(exist_ok=True)
os.environ['TMPDIR']=str(w.resolve())
def pair(label,args,i=0):
    results={}
    for k in ('ms' if i%2==0 else 'sm'):
        results[k]=bench.measure(('../MN/' if k=='m' else '')+'.lake/build/bin/yuta',args,150,2200000000)
    m,s=results['m'],results['s']
    same=m[0]==s[0] and type(m[0])==int and m[0]>=0 and m[4:]==s[4:]
    print(json.dumps([label,args,same,m[:3],s[:3],None if same else results]),flush=True)
    if not same: raise RuntimeError(label)
    return m[0],(m[4]+m[5]).strip()
if __name__=='__main__':
    cases=list(bench.examples())
    assert not set(map(str,Path('Examples').rglob('*.yuta')))-set(sum(cases,[]))
    for i,a in enumerate(cases):
        pair('examples',a,i)
