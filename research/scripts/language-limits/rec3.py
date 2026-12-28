"""Generate one fold for a finite family of demands on each structural child."""
from lab3 import *
import re

def lib(decls):
    return 'Library M { data N { Z; S(N); } '+decls+' }'

def fold(rows):
    # Each row is a closed demand or a demand with an environment, its result
    # at E, and its result at C(n,q). Only q can receive a recursive request.
    tags=' '.join(tag+';' for tag,pat,base,step in rows)
    def arm(col):
        def route(m):
            tag=m[1]
            if tag not in {r[0].split('(')[0] for r in rows}: raise ValueError('unbound request')
            return 'go(q,'+tag+(m[2] or '')+')'
        return 'match i { '+' '.join(r[1]+' => '+re.sub(r'@([A-Za-z]+)(\([^()]*\))?',route,r[col])+';' for r in rows)+' }'
    return lib('type R { E; C(N,R); } data Ask { '+tags+' } fn go(t:R,i:Ask):R { match t { E => '+arm(2)+'; C(n,q) => '+arm(3)+'; } }')

def main():
    check('growing demands',(D/'more/grow.yuta').read_text(),False)
    check('dead calls are not demands',(D/'more/mutual.yuta').read_text())
    check('bad descent',lib('fn f(n:N,m:N):N { match n { Z=>Z; S(k)=>match m { Z=>f(k,S(Z)); S(j)=>f(S(n),j); }; } }'),False)
    # The second split may be hidden under an unused equation (R5b).
    lex=lib('fn f(n:N,m:N):N { match n { Z=>Z; S(k)=>match m as e { Z=>f(k,S(Z)); S(j)=>f(n,j); }; } }')
    check('hidden second descent',lex,False,value='only on a part')
    check('exposed second descent',lex.replace(' as e',''),args=['f','S(S(Z))','S(Z)'],value='Z')
    for bad in ['E','go(t,Top)','let x=go(q,Top); go(q,Top)']:
        check('linear or descent',fold([('Top','Top','E','{ '+bad+' }')]),False)
    x='C(S(Z),C(Z,C(Z,E)))'
    variants=[
        ([('Top','Top','E','@Inner(n)'),('Inner(N)','Inner(m)','C(m,E)','C(m,@Top)')],'Top','C(S(Z), C(Z, E))'),
        ([('Self','Self','E','C(n,@Self)'),('Tail','Tail','E','@Self')],'Tail','C(Z, C(Z, E))'),
        ([('Left','Left','E','@Right'),('Right','Right','E','C(n,@Left)')],'Left','C(Z, E)')]
    for rows,i,want in variants:
        check(i,fold(rows),args=['go',x,i],value=want)
    # The eliminator exposes the constructor to the branch. Materialise its
    # equation only where needed, at the type of the branch.
    named=lib('fn f(n:N):N {match n as e { Z=>Z; S(k)=>{ let h:n==S(k)=e; f(k) }; }}')
    check('named',named,False)
    new=named.replace(' as e','').replace('=e;','=refl;')
    check('branch equation',new,args=['f','S(Z)'],value='Z')
    check('wrong pattern',new.replace('n==S(k)','n==k'),False)
    # An index demand is a proof parameter, never a descent witness.
    fam='data T(i:N){ A:T(Z); B:T(S(Z)); D(index i:N,T(i)):T(i); } '
    check('missing demand',lib(fam+'fn f(k:T(Z)):N { match k { A=> Z; D(j,g)=> S(f(g)); } }'),False,value='no case for B')
    fixed=lib(fam+'fn go(index i:N,k:T(i), e:i==Z):N { match k { A=> Z; B=>match e {}; D(j,g)=>S(go(j,g,e)); } } fn f(k:T(Z)):N { go(Z,k,refl) }')
    check('wrong index',fixed.replace('T(i)):T(i)','T(S(Z))):T(i)'),False)
    check('fixed',fixed,args=['f','D(Z,D(Z,A))'],value='S(S(Z))')
    # An acyclic helper between strict requests can be inlined at the
    # call, preserving the other entry point. Do not unfold the cycle.
    inline=lib('data B {T;F;} fn a(n:N):N {match n { Z=>Z; S(k)=>match T {T=>a(k); F=>Z;};}} fn c(b:B,k:N):N {match b {T=>a(k); F=>Z;}}')
    check('same size via helper',inline.replace('T=>a(k);','T=>a(S(k));',1),False)
    check('different subject',inline,args=['c','T','S(Z)'],value='Z')
    # Integrate the original hand encodings rather than copying their definitions.
    base=(D/'tools/r.py').read_text().split('BASE="""')[1].split('"""')[0]
    for block in re.split('^## ',(D/'cases/design.txt').read_text(),flags=re.M):
        header,_,body=block.partition('\n')
        if header.startswith(('hand-','wish-')):
            name,_,args=header.partition('|')
            check(name,'Library M { '+base+body+' }',name.startswith('hand-'),args.split()[1:])
if __name__=='__main__':main()
