from run import *
import collections,itertools
def test(v,s,args=()):
    return brief(invoke(v,['run','/dev/stdin','--',*args] if args else ['/dev/stdin'],5,512,s))
def branches():
    # k=S(b) is needed even to construct the output. Injectivity leaves a=b.
    for subject,pre,as_,idx in itertools.product(['a','b','w','add(a,Z)'],['','let u = a; '],['',' as q'],['','index ']):
        for j in range(4):
            s="""Library M { data N { Z; S(N); }
data W(x:N,y:N) { K(index k:N):W(k,k); }
type V(x:N) { C(index k:N):V(k); }
fn add(x:N,y:N):N { match x { Z => y; S(t) => S(add(t,y)); } }
"""
            goal=['(V(a),W(S(b),S(b)))','(V(b),W(S(b),S(b)))','W(S(b),S(b))','W(S(b),S(b))'][j]
            body=['(v,K(k))','(v,K(k))','K(k)','let r:W(S(b),S(b)) = K(k); rewrite h; r'][j]
            if j==3: outer='law'; arg=',h:add(a,Z) == b'
            else: outer='fn'; arg=',v:V(a)' if j<2 else ''
            arms='K(x) => { '+body+' };' if subject=='w' else 'Z => { '+body+' }; S(x) => { '+body+' };'
            tail='match '+subject+as_+' { '+arms+' }'
            if j==2: tail='let r:W(S(b),S(b)) = K(k); '+tail
            s+=outer+' f('+idx+'a:N,b:N,w:W(S(a),S(b))'+arg+'):'+goal+' { match w { K(k) => { '+pre+tail+' }; } }'
            if j==2: s+='law l(a:N,b:N,w:W(S(a),S(b))):f(a,b,w) == f(a,b,w) { refl }'
            yield s+' }',([] if j==3 else ['f','Z','Z','K(S(Z))']+(['C(Z)'] if j<2 else []))
def run():
    c=collections.Counter()
    for i,(s,args) in enumerate(branches()):
        rs=[test(v,s,args) for v in ['WB','MN','L4']]
        c[tuple(r[0] for r in rs)]+=1
        if not rs[0][0] and rs[0][:2]!=rs[2][:2]: print('CHANGE',i,s,rs,flush=True)
    print('given',c,flush=True)
def sites():
    # Vary the child, index and recursive target independently.
    c=collections.Counter()
    for idx,target,once in itertools.product(['v','Z','S(Z)'],['g','k','D(v,g)','A','other','j'],['','once ']):
        s="""Library M { data N { Z; S(N); }
data T(i:N) { A:T(Z); B:T(S(Z)); D(index v:N, """+once+'g:T('+idx+')):T(v); } fn f(k:T(Z),other:T(Z)):N { match k { A => Z; D(v,g) => S(f('+target+',other)); } } }'
        # A linear call cannot feed a reusable field.
        if once: s=s.replace('fn f(k:', 'fn f(once k:').replace('S(N);','S(once N);')
        if target=='j': s=s.replace('S(f(j,other))','{ let j = g; S(f(j,other)) }')
        r=test('L4',s)
        c[target,idx,r[0]]+=1
        if r[0]==0 and (target not in ('g','j') or idx=='S(Z)'): print('SITE',s,r)
        if target=='g' and idx!='S(Z)' and r[0]: print('MISS',s,r)
        if r[0]==0: print('child',idx,once,test('L4',s,['f','D(Z,A)','A'])[:2])
    print('sites',c,flush=True)
def holes():
    # Present the same cyclic group in different declaration and demand orders.
    c=collections.Counter()
    for n in [1,2,4,8]:
        for rev,first,twice in itertools.product([False,True],repeat=3):
            rows=[f'data T{i} {{ L{i}; D{i}(T{i+1}); }}' for i in range(n)]
            if rev: rows.reverse()
            head='Spec Q { data N { Z; S(N); } data F[A]; '+''.join(rows)+f'data T{n} {{ L{n}; D{n}(F[T0]); }}'
            k=n if first else 0
            head+=f'fn leaf(t:T{k}):N {{ match t {{ L{k} => Z; D{k}(f) => S(Z); }} }} fn all(t:T{k}):N; }}'
            s=head+' Impl I : Q { data F[A] { F('+('A,A' if twice else 'A')+'); E; } fn all(t) { S(leaf(t)) } }'
            value=f'D{n}(E)'
            for i in reversed(range(k,n)): value=f'D{i}('+value+')'
            r=test('L4',s,['I.all',value])
            c[r[0],r[1][:42]]+=1
            if r[:2]!=(0,'S(S(Z))'): print('HOLE',n,rev,first,twice,s,r,flush=True)
    print('hole',c,flush=True)
if __name__=='__main__':
    run()
    sites()
    holes()
