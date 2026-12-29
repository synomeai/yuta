"""Use actual build/Reread/kernel. Keep the unnormalized terms for comparison."""
from common import *
import random,itertools
from collections import Counter
base='Spec Nat { data N { Z; S(N); } } Proof Q : Nat { '
marks=['','reuse ','once ','index ','erase ','ghost ']
def matrix():
    for what,q,d in itertools.product(['fn','law'],marks,['','<- ']):
        for v in ['','once ','reuse ']:
            for ty,body in [('N','z'),('(N,N)','(z,Z)'),('N -> N','fn(k) { z }'),('z == z','refl')]:
                yield base+f'{what} go(x:N,y:N,{v}z:N,{q}e:x == y): {ty} {{ rewrite {d}e; {body} }} }}'
        for g in ['x','y','Z']:
            yield base+f'{what} go(x:N,y:N,{q}e:x == y): {g} == {g} {{ rewrite {d}e; refl }} }}'
def generated(i):
    r=random.Random(18630+i);pick=r.choice
    what=pick(['fn','law']);q=pick(marks);v=pick(marks);d=pick(['','<- '])
    f='fn f(n:N):N { match n { Z => Z; S(k) => '+pick(['f(k)','S(f(k))','k'])+'; } } '
    var=pick(['x','y','Z','f(x)','f(y)','S(x)'])
    ep=pick(['x == y','x == x','y == Z','f(x) == Z','Z == f(y)'])
    goal,b=pick([(var+' == '+var,'refl'),('N','z'),('N -> N','fn(a) { z }'),('(N,N)','(z,x)'),('f(x) == f(x)','refl'),('V('+var+')','C('+var+')'),(ep,'e')])
    pre=base+f+'data V(n:N) { C(index n:N): V(n); } '
    if i%8==0:
        pre+='type R { K; } '
        goal,b=pick([('R','u'),('(N,R)','(z,u)'),('R -> R','fn(a) { a }')])
        v='once u:R,'+v
    if i%8==1:
        ep='a == b'
        v='a:V(x),b:V(x),'+v
        goal,b=pick([('V(x)','a'),('a == a','refl'),('z == z','refl'), ('x == x','refl')])
    body=f'rewrite {d}e; '+(pick(['','rewrite e; ','rewrite <- e; ']) if i%8==2 else '')+b
    if i%8==3:body='match f(x) as h { Z => { '+body+' }; S(k) => { '+body+' }; }'
    if i%8==4:body='let w = Z; '+body
    if i%8==5:body='match y { Z => { '+body+' }; S(k) => { '+body+' }; }'
    return pre+f'{what} go(x:N,y:N,{v}z:N,{q}e:{ep}): {goal} {{ {body} }} }}'
def interaction():
    f='fn f(x:N):N { match x { Z => Z; S(k) => f(k); } } '
    for q,d in itertools.product(marks,['','<- ']):
        for b in ['refl','rewrite e; refl','match f(x) as h { Z => h; S(k) => h; }','match x as h { Z => p; S(k) => p; }']:
            for eq in ['x == x','x == Z','f(x) == Z','y == Z']:
                yield base+f+f'law go(x:N,y:N,p:f(x) == f(x),{q}e:{eq}): f(x) == f(x) {{ rewrite {d}e; {b} }} }}'
def mark(s):return s.split(' ',1)[0]
def main():
    lists=[list(matrix()),[generated(i) for i in range(1200)],list(interaction())]
    for tag,all_ in zip(['matrix','random','combined'],lists):
        c=Counter(); diff=Counter()
        with (work/(tag+'.tsv')).open('w') as log:
            for i in range(0,len(all_),60):
                src=all_[i:i+60]
                data=[check(m,src) for m in modes]
                for j,rs in enumerate(zip(*data)):
                    status=''.join('+' if mark(a)=='ok' else '-' if mark(a)=='reject' else mark(a)+'!' for a in rs)
                    c[status]+=1
                    flags=[a.split(' ')[1] if a.startswith('ok ') else '-' for a in rs]
                    terms=[a.split(' ',2)[2] if a.startswith('ok ') else '-' for a in rs]
                    pattern=lambda xs:''.join(str(xs.index(s)) for s in xs)
                    t=pattern(terms); w=pattern(flags)
                    diff[status,w,t]+=1
                    print(i+j,status,w,t,flags,src[j],sep='\t',file=log)
                    if '!' in status:print('unexpected',src[j],[(s[:90]) for s in rs],flush=True)
        print(tag,len(all_),len(set(all_)),c,diff,flush=True)
if __name__=='__main__':main()
