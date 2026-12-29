"""Check the same programs with the two CLI binaries and recheck generated programs."""
from run import *
from collections import Counter
def call(m,*args):
    rc,o,e,t=run([exe(m),*args])
    if rc not in (0,1):raise RuntimeError((m,rc,o,e))
    return rc,(o+e).strip()
P=work/'names.yuta'
V=work/'version.yuta'
T=work/'move.yuta'
def both(tag,src,extra=()):
    P.write_text(src)
    args=['run',P,'--',*extra] if extra else [P]
    a,b=[call(m,*args) for m in ('MN','NN')]
    if a[0]==0 and a!=b:print('CHANGE',tag,a,b)
    print(tag,a[0],b[0],b[1].replace(str(P),'')[:124].replace('\n',' '),flush=True)
if __name__=='__main__':
    base='Spec A { data N { 0; 1(N); } data B { 0; 1; } data W { 0(B); 5; } } Spec L { use A; %s }'
    for i,src in enumerate(['fn f: N { A.1 }','fn f: B { A.1 }','fn f: N { A.5 }','fn f: W { A.0 }','fn f: W { A.0(A.1) }','fn f: B -> W { A.0 }','fn f: N -> N { A.1 }','fn f: A.0 { A.1 }','fn f(x:N): N { match x { A.0 => 0; A.1(j) => j; } }','fn f(x:N): N { match x { 0 => 0; A.0 => 1; A.1(j) => j; } }','fn f(x:N): N { match x { A.1 => 0; _ => 1; } }','fn f: N { let x = A.1; x }','fn f: B { let x:B = A.0; x }']):
        both(i,base%src)
    both('zero','Spec A { data B { 0; 1; } data T { 0(B); } fn f: T { A.0 } } Proof ByA : A { law ok: f == 0(0) { refl } }')
    both('other','Spec A { data D { 5; } data N { 0; S(N) = 1; } fn f:N { A.5 } }')
    both('ctor','Spec A { data B { 0; 1; } data T { 0(B); } fn ap(g:B -> T): T { g(1) } fn f:T { ap(A.0) } } Proof ByA : A { law ok: f == 0(1) { refl } }')
    both('typed','Spec A { data N { 0; 1; } data T(n:N) { C: T(0); } fn f:T(A.0) { C } }')
    both('qualified-only','Spec A { data N { 0; 1; } fn f: N { let a = A.0; a } }')
    for ns in ['0','1','12','250']:
        text='Spec S { data T; data N { %s(T); X; } fn f: N; }'%ns
        V.write_text(text)
        for m in ['MN','NN']:
            rc,out=call(m,'exchange',V,'--',V)
            print('exchange',ns,m,rc,'S@2.'+ns+'(' in out,out[:70])
    V.write_text('Spec S { data T; data N { 0(T); 1; } fn f: N; } Impl I : S { data T { X; } fn f { 0(X) } }')
    move='Impl M : Exchange { use I; use I@2; data SameT(a:T,b:T@2) { All(a:T,b:T@2): SameT(a,b); } fn moveT(s) { match %s { S@2.0(x) => x; S@2.1 => I@2.X; } } } Proof P : Exchange(M) { law movedT(s) { All(s,I@2.X) } law f_same { 0(I.X,I@2.X,All(I.X,I@2.X)) } }'
    for x in ['f@2','S@2.0(I@2.X)']:
        T.write_text(move%x)
        print('move',x,call('NN','exchange',V,'--',V,'--',T))
    for n in ['0','1','2','250']:
        for q in ['','A.','B.']:
            src='Spec A { data N { '+n+'; X; } } Spec B { data N { '+n+'; Y; } } Spec S { use A; use B; fn f:A.N { '+q+n+' } }'
            V.write_text(src);P.write_text(src.replace('f:A.N','f:B.N'))
            for z in [V,P]:
                print('compare',n,q,z.name,call('NN','compare',V,'--',z)[1][:108])
    status=Counter()
    for d in range(1,11):
        for n in [0,1,2,8,13,21]:
            s='Spec A { data N { 0; S(N) = 1; } fn f(x:N):N { match x { 0 => %d; S(k) => %s; } } }'%(n,'S('*d+'k'+')'*d)
            P.write_text(s)
            for args in [[P],['run',P,'--','f','2'],['compare',P,'--',P],['exchange',P,'--',P]]:
                a,b=[call(m,*args) for m in ('MN','NN')]
                status[(a[0],b[0],a==b)]+=1
                if a!=b:print('CHANGE',s,a,b)
    print('old',status)
