"""Closed example graph after resolution. No inference of type identity."""
from lab3 import *

def graph(rows):
    # Each body is exactly one resolved constant in this fragment.
    owner={sym:spec for spec,sym,_ in rows}
    if len(owner)!=len(rows) or 'Z' in owner: raise ValueError('ambiguous')
    edges={s:{owner[v]} if v!='Z' else set() for s,k,v in rows}
    done=[]
    while len(done)<len(edges):
        p=next((s for s in edges if s not in done and edges[s]<=set(done)),None)
        if p is None:return None
        done.append(p)
    return edges,done

def program(rows,plan=None):
    names=[s for s,_,_ in rows]
    edges,order=plan or ({s:set(names)-{s} for s in names},names)
    out='Library S {data N {Z;}} '
    for s,k,_ in rows:out+='Spec '+s+' {use S; fn '+k+':N;} '
    for s in order:
        k,v=next((k,v) for t,k,v in rows if s==t)
        out+='Impl I'+s+' : '+s+' { '+''.join('use '+d+'; ' for d in sorted(edges[s]))+'fn '+k+' { '+v+' } } '
    return out

def relation(old,new):
    return ('Library M { data N {Z; S(N);} data Old(n:N) {OLD(n:N):Old(n);} data New(n:N) {NEW(n:N):New(n);} '
      'data Rel(n:N,x:Old(n),y:New(n)){ Is(n:N):Rel(n,OLD(n),NEW(n)); } '
      'fn move(index n:N,x:Old(n)):New(n){match x { OLD(k)=>NEW(k); }} '
      'law moved(n:N,x:Old(n)):Rel(n,x,move(n,x)){ match x {OLD(k)=> Is(k);} } }').replace('OLD',old).replace('NEW',new)

def main():
    for x,y in [('b','a'),('b','Z'),('Z','a'),('Z','Z')]:
        rows=[('A','a',x),('B','b',y)]
        check('all imports',program(rows),False,value='filled in a circle')
        sol=graph(rows)
        if (x,y)==('b','a'):
            assert sol is None
        else:
            check('resolved '+str(sol[1]),program(rows,sol))
            if x=='b':check('lost edge',program(rows,sol).replace('use B;',''),False)
    check('filled family MN control',(D/'more/fill.yuta').read_text())
    # L8. One private client with a fresh name, no external references.
    # Recheck it on the public side of the affected SCC, never as the filler.
    joined=(D/'more/join3.yuta').read_text()
    check('join fails',joined,False,value='refers back to T')
    spec,tail=joined.split('Impl I : Q')
    impl,client=tail.split('Library U { use Q;')
    decl=client.rstrip()[:-1]
    check('open client',spec+'Library U { use Q;'+client)
    def regroup(where):
        before='Impl I : Q'
        if where=='spec':return spec.rstrip()[:-1]+decl+'} '+before+impl
        return spec+before+impl.rstrip()[:-1]+decl+'}'
    check('public group',regroup('spec'),args=['test'],value='L')
    decl=decl.replace('f(L)','D(K(L))')
    check('hidden ctor',regroup('spec'),False,value='not public')
    check('why not the filler',regroup('impl'),args=['test'],value='D(K(L))')
    version='Spec S { data N { Z; S(N); } data T(n:N); } Impl I : S { data T(n:N) { A(n:N):T(n); } }'
    with tempfile.TemporaryDirectory(dir=TMP) as td:
        oldfile,newfile=[Path(td)/f for f in ['old.yuta','new.yuta']]
        for path,src in [(oldfile,version),(newfile,version.replace('A(','B('))]:
            check(path.stem,src)
            path.write_text(src)
        rc,msg,*_=brief(invoke('MN',['exchange',oldfile,'--',newfile],12,1024))
        print('X2',rc,msg.replace(td+'/',''))
        assert rc==1 and 'such a state cannot be exchanged yet' in msg
    for old,new in [('A','B'),('From','To')]:
        rel=relation(old,new)
        check('same index',rel,args=['move','S(Z)',old+'(S(Z))'],value=new+'(S(Z))')
        check('bad index',rel.replace('=>'+new+'(k)','=>'+new+'(Z)'),False)
        check('bad relation',rel.replace('=> Is(k)','=> Is(Z)'),False)
if __name__=='__main__':main()
