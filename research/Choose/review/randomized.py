from limit import *
from random import Random
from tempfile import TemporaryDirectory
r=Random(20261228)
y='.lake/build/bin/yuta'
main='../MN/'+y
counts={}
def call(cmd,fs,exe=y):
    counts[cmd]=counts.get(cmd,0)+1
    if cmd=='check': return run(exe,*fs)
    if cmd=='run': return run(exe,cmd,*fs,'--','C.answer')
    if cmd=='fill': return run(exe,cmd,*fs)
    return run(exe,cmd,*fs,'--',*fs)
def check(ok,*args):
    if not ok: raise AssertionError((n,parts,args))
with TemporaryDirectory(dir=tmp) as td:
    for n in range(48):
        v=r.choice(['','Two','Three'])
        s='S'+v
        i,j,p,q=[x+v for x in 'IJPQ']
        a,b=r.sample(['L','H'],2)
        parts=[f'Spec {{}}{s} {{ data B {{ L; H; }} fn f: B; law ok: f == f; }}',
               f'Impl {i} : {s} {{ fn f {{ {a} }} }}',f'Proof {p} : {s}({i}) {{ law ok {{ refl }} }}',
               f'Impl {j} : {s} {{ fn f {{ {b} }} }}',f'Proof {q} : {s}({j}) {{ law ok {{ refl }} }}',
               f'Library D {{ use {s}; fn read: B {{ f }} }}',
               'Library C { use D; fn answer: B { read } }']
        def files(term,idx,old=False):
            fs=[]
            for k in idx:
                f=Path(td,f'{k}.yuta')
                t=parts[k].replace('{}',term)
                if old:t=t.replace(f'({i})',' for '+i)
                f.write_text(t)
                fs.append(f)
            return fs
        idx=[0,1,2,5,6]
        r.shuffle(idx)
        for cmd in ['check','run','fill','compare','exchange'] if n<6 else ['check','run']:
            x=call(cmd,files('',idx))
            z=call(cmd,files('',idx,True),main)
            check(x==z,cmd,x,z)
        idx=list(range(7))
        base={}
        for term,val in [(f'({i}, {p}) : ',a),(f'({j}, {q}) : ',b),('',None)]:
            r.shuffle(idx)
            fs=files(term,idx)
            x=call('check',fs)
            check(x[0]==0,x)
            z=call('run',fs)
            check(z==(0,val) if val else z[0]==1 and all(t in z[1] for t in [i,j,p,q]),z)
            if n<10:
                for cmd in ['compare','exchange']:
                    z=call(cmd,files(term,range(7)))
                    check(base.setdefault(cmd,z)==z,cmd,z,base)
        k=r.choice([3,4])
        parts[k]=parts[k].replace('{ '+b+' }','{ bad }').replace('refl','bad')
        fs=files(f'({i}, {p}) : ',idx)
        for cmd in ['check','run','fill','compare','exchange']:
            z=call(cmd,fs)
            check(z[0]==1 and 'bad' in z[1],cmd,z)
print(counts)
# Vary both constants independently and include mismatched pairs.
with TemporaryDirectory(dir=tmp) as td:
    for n in range(64):
        a,b=r.choices('LH',k=2)
        term=r.choice(['(I, P) : ','(J, Q) : ','(I, Q) : ',''])
        parts=['Spec '+term+'S { data B { L; H; } fn f: B; law a: f == L; }',
            'Impl I : S { fn f { '+a+' } }','Proof P : S(I) { law a { refl } }',
            'Impl J : S { fn f { '+b+' } }','Proof Q : S(J) { law a { refl } }',
            'Library C { use S; fn answer: B { f } }']
        fs=[]
        for k,t in enumerate(parts):
            path=Path(td,f'{k}.yuta')
            path.write_text(t)
            fs.append(path)
        r.shuffle(fs)
        for cmd in ['check','run']:
            z=call(cmd,fs)
            if term=='(I, Q) : ':check(z[0]==1 and 'type mismatch' in z[1],z)
            elif 'H' in [a,b]:check(z[0]==1 and 'two sides differ' in z[1],z)
            elif cmd=='check':check(z[0]==0,z)
            elif term:check(z==(0,'L'),z)
            else:check(z[0]==1 and 'choose one' in z[1],z)
print(counts)

# All subsets of each ring, including exactly one missing edge. Only the
# complete ring of adopted implementations must fail at link time.
for size in range(2, 5):
    with TemporaryDirectory(dir=tmp) as td:
        for mask in range(1 << size):
            n = (size, mask)
            parts = []
            for k in range(size):
                pick = 'Edge' if mask & (1 << k) else 'Base'
                parts.extend([
                    f'Spec {pick}{k} : S{k} {{ data B{k} {{ L{k}; }} fn f{k}: B{k}; }}',
                    f'Impl Base{k} : S{k} {{ fn f{k} {{ L{k} }} }}',
                    f'Impl Edge{k} : S{k} {{ use S{(k+1)%size}; fn f{k} {{ L{k} }} }}'])
            parts.append('Library C { use S0; fn answer: B0 { f0 } }')
            r.shuffle(parts)
            path = Path(td, 'ring.yuta')
            path.write_text('\n'.join(parts))
            for cmd in ('check','run'):
                z = call(cmd,[path])
                if mask == (1 << size)-1:
                    check(z[0]==1 and 'circle' in z[1],cmd,z)
                else:
                    check(z==(0,'checked' if cmd=='check' else 'L0'),cmd,z)
print(counts)
