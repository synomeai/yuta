"""B60/61 and B64 regression cases. No changes to the example files."""
import itertools as it
import json
from pathlib import Path
from statistics import median
from subprocess import run
from tempfile import TemporaryDirectory
from time import perf_counter_ns

root = Path(__file__).resolve().parents[2]
def read(name):
    return (root / 'Examples' / (name+'.yuta')).read_text()

def change(s, old, new):
    assert old in s, old
    return s.replace(old, new)

def exercise(tmp):
    paths = {}
    def invoke(cmd, *args, code=0, reason=''):
        for s in args:
            if s not in paths:
                paths[s] = tmp / f'{len(paths)}.yuta'
                paths[s].write_text(s)
        p = run([root/'.lake/build/bin/yuta-old',cmd,*(paths[s] for s in args)],
                capture_output=True, text=True,timeout=30)
        msg = p.stdout + p.stderr
        assert (code is None or p.returncode == code) and reason in msg, (cmd,code,reason,msg)
        return p.returncode, msg

    x,y,z = map(read,['B60/Spec','B60/Impl','B60/Proof'])
    split = read('B61/Impl')
    for marker, src, reason in [('  law ',x,'invalid law coverage'),('  fn ',z,'proof must cover')]:
        rows = [t for t in src.splitlines(True) if t.startswith(marker)]
        assert len(rows)==12
        for t in rows:
            args = (x.replace(t,''),y) if src==x else (x,y,z.replace(t,''))
            invoke('verify',*args,code=1,reason=reason)
    old='Taken(One0(a), b)'
    draft=change(y,old,'Taken(One0(?left), ?right)')
    g=json.loads(invoke('goals',x,draft,code=3)[1])
    assert g['groups'][0]['rows'][0]['terms']=={'?left':'a','?right':'b'}
    assert len(g['pendingProofs'])==12
    invoke('verify',read('B61/NatSpec'),read('B61/NatFold'),code=3,reason='needs-constructor')
    for impl, (l,r), proof in it.product([y,split],it.product('ab',repeat=2),[(),(z,)]):
        src=change(impl,old,f'Taken(One0({l}), {r})')
        reason='budget' if l==r else 'verified' if l=='a' else 'take1'
        invoke('verify',x,src,*proof,code=int(l+r!='ab'),reason=reason)
    swap='Taken(One0(b), a)'
    invoke('verify',change(x,old,swap),change(y,old,swap),z)
    print('KB3-7: 24 omissions rejected; 16 assignments checked; changed contract accepted')
    a,b,c=map(read,['B64/Order','B63/Ring','B64/Front'])
    rev=change(b,'First(Snoc(t,x),y)','First(Snoc(t,y),x)')
    spec=change(a,'word(q,x)','word(x,q)')
    no=change(c,'induct Empty;','')
    for i in [b,change(b,'visit(','route('),change(b,'Miss(h)','Saved(h)'),
              change(b,'S(j),b,S(e),q,w,h','S(j),b,e,q,w,h')]:
        invoke('check',i)
        invoke('induct',a,i,c)
    invoke('check',rev)
    invoke('induct',a,rev,c,code=1,reason='order mismatch')
    dup=change(b,'First(Snoc(t,x),y)','First(Snoc(t,x),x)')
    for cmd,args in [('check',(dup,)),('induct',(a,dup,c))]:
        invoke(cmd,*args,code=1,reason='budget')
    for old,new,why in [('ih,field','ih,ih','ih required'),('ih,field','field,field','ih required'),
                        ('Impl.Rotation','Impl.Other','Rotation')]:
        invoke('induct',a,b,change(c,old,new),code=1,reason=why)
    cases=list(it.product([a,spec],[b,rev],[c,no]))
    expected=[0,1,1,1,1,1,0,1]
    results=[invoke('induct',*t,code=v)[0] for t,v in zip(cases,expected)]
    for idx,counts in [((),(64,12,12)),((0,1),(16,2,2)),((0,2),(16,2,2)),
                       ((1,2),(16,2,2)),((0,1,2),(8,0,0))]:
        ps=[(results[i],results[j]) for i,j in it.product(range(8),repeat=2)
            if all(cases[i][k]==cases[j][k] for k in idx)]
        assert (len(ps),ps.count((0,1)),ps.count((1,0)))==counts
        print('KB9 key',idx,'pairs, false accepts, false rejects',counts)
    tasks=[('verify',x,y),('verify',x,y,z),('verify',x,split,z),('induct',a,b,c)]
    times=[[] for _ in tasks]
    for j in range(22):
        for k in range(4):
            i=(k+j)%4
            start=perf_counter_ns()
            invoke(*tasks[i])
            if j>=2:
                times[i].append((perf_counter_ns()-start)/1e6)
    for name,ts in zip(['auto','explicit','split','front'],times):
        print('KB10',name,'median ms',round(median(ts),3))

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    with TemporaryDirectory() as d:
        exercise(Path(d))
