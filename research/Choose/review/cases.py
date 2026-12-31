from limit import *
from tempfile import TemporaryDirectory
d=Path(__file__).parent
y='.lake/build/bin/yuta'
def commands(p):
    return [[p],['run',p,'--','f'],['fill',p],['compare',p,'--',p],['exchange',p,'--',p]]
def expect(args,code,*words,exe=y):
    rc,msg=run(exe,*args)
    assert rc==code and all(x in msg for x in words),(args,rc,msg,words)
    return msg
def reject(p,*words):
    for args in commands(p):expect(args,1,*words)
with TemporaryDirectory(dir=tmp) as td:
    p=Path(td,'a.yuta')
    def put(t):
        p.write_text(t)
        return p
    s='Spec (I, P) : S { data B { L; H; } fn f: B; law a: f == L; }\n'
    i='Impl I : S { fn f { L } }\n'
    q='Proof P : S(I) { law a { refl } }\n'
    j=i.replace('Impl I','Impl J')
    r=q.replace('P : S(I)','Q : S(J)')
    base=s+i+q+j+r
    for pair,words in [('J, P',['S(I)','S(J)']),('I, J',['not a proof']),('P, I',['not an Impl']),('N, P',['S(N)','S(I)']),('I, R',['T','S(I)']),('K, R',['not an Impl'])]:
        reject(put(base.replace('I, P',pair)+'Spec T { data C { Z; } fn g: C; law b: g == g; } Impl K : T { fn g { Z } } Proof R : T(K) { law b { refl } }'),*words)
    for pair in ['I, N','N, M']:
        put(base.replace('I, P',pair))
        expect([p],0,'open')
        expect(['run',p,'--','f'],1,'N','not given')
    for sel in ['(I, P) : ','(J, Q) : ','         ','(M, N) : ']:
        x=base.replace('(I, P) : ',sel)
        reject(put(x.replace('Impl J : S { fn f { L','Impl J : S { fn f { H')),'two sides differ')
        reject(put(x.replace('law a { refl }','law a { bad }')),'bad')
    split='''Spec S { type A; fn f: A; fn g: A; law a: f == f; law b: g == g; }
Impl I : S { type A { L; } }
Impl J : S { fn f { L } fn g { L } }
Proof P : S(I) { law a { refl } }
Proof Q : S(I) { law b { refl } }'''
    reject(put(split),*[x+': nothing fills S.'+k for x,k in [('I','f'),('I','g'),('J','A'),('P','b'),('Q','a')]])
    for extra in ['',i,i+q]:
        put(s.replace('I, P','I, ?p').replace('law a:', 'law b: f == f; law a:')+extra.replace('law a {','law b { refl } law a {'))
        for args in commands(p)[:2]:expect(args,1,'unfinished','?p : S(I)','S.a','S.b')
    for source in [''+s+i+q+q.replace('Proof P','Proof R'),base]:
        put(source.replace('(I, P) : ',''))
        expect([p],0,'open')
        expect(['run',p,'--','f'],1,'(I, P)','(I, R)' if 'Proof R' in source else '(J, Q)')
    for client in ['fn g: B { f }','fn g: B { bad }','law t: f == H { refl }']:
        outs=[]
        for sel in ['(I, P) : ','(J, Q) : ','         ']:
            put(base.replace('(I, P) : ',sel)+'Library U { use S; '+client+' }')
            outs.append(run(y,p))
        assert outs[0]==outs[1] and (outs[0]==outs[2] or all(x[0]==0 for x in outs)),outs
    put((d/'implicit.yuta').read_text())
    for args,code,word in zip(commands(p),[0,0,0,0,1],['checked','L','f','equivalent','Spec Exchange']):
        expect(args,1,'needs an implementation')
        expect(args,code,word,exe='../MN/'+y)
    put((d/'cycle.yuta').read_text())
    expect([p],0,'checked')
    expect(['run',p,'--','f'],0,'L')
    before=[run(y,*args) for args in commands(p)[3:]]
    put(p.read_text().replace('Spec A','Spec X'))
    expect([p],0,'checked')
    expect(['run',p,'--','f'],0,'L')
    assert before==[run(y,*args) for args in commands(p)[3:]]
    x=p.read_text()
    put(x.replace('Spec D','Spec Y'))
    expect([p],1,'circle')
    expect(['run',p,'--','f'],1,'circle')
    put(x)
    put(p.read_text().split('Impl Y')[0])
    expect(['run',p,'--','f'],0,'L')
    reject(d/'pending.yuta','P: nothing fills S.b','?p : S(I)','S.a','S.b')
    for args, code, word in zip(commands(d/'orphan.yuta'),[0,1,1,0,1],
                               ['open','not given','not given','equivalent','Spec Exchange']):
        expect(args,code,word,'Q was not checked because I was not given')
    expect([put((d/'orphan.yuta').read_text()+i)],1,'unknown name bad')
with TemporaryDirectory(dir=tmp) as td:
    z=Path(td,'z.yuta')
    z.write_text('Spec S {}')
    expect([d/'extra.yuta'],1,'unknown name bad')
    expect(['compare',z,'--',z,'--',d/'extra.yuta'],1,'unknown name bad')
    f=d/'draft.yuta'
    expect([f],1,'unfinished','?p')
    expect(['exchange',f,'--',f,'--',d/'move.yuta'],0,'exchangeable','adoption (I, ?p) for S is unfinished')
    expect(['fill',f],0,'Proof ShownS')
with TemporaryDirectory(dir=tmp) as td:
    f=d/'ready.yuta'
    first=Path(td,'first.yuta')
    first.write_text(f.read_text().splitlines()[0])
    expect([first],1,'S.a')
    for args in [[f],['run',f,'--','g']]:
        expect(args,1,'unfinished','?p : S(I)','S.a','⊢')
    full=Path(td,'full.yuta')
    full.write_text(f.read_text()+'''Impl I : S { use U; fn f { L } }
Spec U { data D { A; } fn h: D; }
Impl X : U { fn h { A } }
Impl Y : U { fn h { A } }''')
    expect([full],1,'unfinished','?p : S(I)','S.a','⊢')
    for args in commands(d/'body.yuta'):
        expect(args,1,'P: nothing fills S.b','?x')
    for a,b in [('S','T'),('T','S')]:
        fs=[d/f'order{k}.yuta' for k in [a,b]]
        msg=expect(['exchange',*fs,'--',*fs],1,'f_same','g_same')
        assert (msg.index('f_same')<msg.index('g_same'))==(a=='S')
print('cases passed')
