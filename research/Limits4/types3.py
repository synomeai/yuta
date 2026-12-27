"""Reify a finite type description as a named family. Tests on MN."""
from lab3 import *

def lib(x):
    return 'Library M { data N {Z; S(N);} data V(n:N) { V(n:N):V(n); } '+x+' }'

def family(name,params,rows):
    # Already resolved telescope. Each row supplies its result indices.
    return 'data '+name+'('+params+') { '+''.join(
        c+('('+fs+')' if fs else '')+':'+name+'('+ix+'); ' for c,fs,ix in rows)+'} '

def package(name,ctor,fields):
    return family(name,'n:N',[(ctor,'index n:N,'+fields,'n')])

def main():
    for label,x in [
      ('universe','fn f(n:N):match n {Z=>N; S(k)=>V(k);} {Z}'),
      ('open key','data Box[A] { Put(A); } fn f(n:N,v:V(n)):Box[V(n)] { Put(v) }'),
      ('pair equality','fn f(n:N,a:(V(n),N),b:(V(n),N),h:a==b):N { Z }'),
      ('mutual','data P(n:N) { P0:P(Z); PS(n:N,Q(n)):P(S(n)); } data Q(n:N) { Q0:Q(Z); QS(n:N,P(n)):Q(S(n)); }'),
      ('pair field','data T { E; C((N,T)); }'),
      ('negative','data T { E; C(T -> N); }')]:
        check(label,lib(x),False)
    for name,c,fields,decl,args in [('BoxV','Put','V(n)','v:V(n)','v'),('PV','Pair','V(n),N','v:V(n),k:N','v,k')]:
        ty=name+'(n)'
        wrap=package(name,c,fields)
        body='fn f(n:N,'+decl+'):'+ty+' { '+c+'(n,'+args+') } '
        law='law keep(n:N,a:'+ty+',b:'+ty+',h:a==b):a==b { h }'
        consume='fn usePair(n:N,a:'+ty+',b:'+ty+',h:a==b):N { Z }'
        check(name,lib(wrap+body+law+consume))
        check('wrong index',lib(wrap+body.replace(c+'(n,',c+'(Z,')),False)
    tags='data Tag { Left; Right; } '
    both=tags+family('Both','s:Tag,n:N',[(p+'0','',side+',Z') for p,side in [('P','Left'),('Q','Right')]]+
        [(p+'S','index n:N,Both('+other+',n)',side+',S(n)') for p,side,other in [('P','Left','Right'),('Q','Right','Left')]])
    case='fn test:Both(Left,S(Z)) { PS(Z,Q0) }'
    check('tagged SCC',lib(both+case),args=['test'],value='PS')
    check('wrong tag',lib(both+case.replace('Q0','P0')),False)
    # Type selection with explicit injections and projections, no universe.
    out=tags+family('Out','s:Tag',[('L','N','Left'),('R','V(Z)','Right')])
    run='fn f(s:Tag):Out(s) {match s { Left=>L(Z); Right=>R(V(Z)); }} fn get(x:Out(Left)):N {match x {L(a)=>a;}} fn test:N {get(f(Left))}'
    check('finite choice',lib(out+run),args=['test'],value='Z')
    check('wrong fibre',lib(out+run.replace('get(f(Left))','get(f(Right))')),False)
    check('flatten',lib('data T { E; C(N,T); } fn f(t:T):N { match t { E=>Z; C(n,u)=>S(f(u)); } }'),args=['f','C(Z,E)'],value='S(Z)')
    for i,j in [('a','c'),('b','d')]:
        law='law test(a:N,b:N,c:N,d:N,e:(a,b)==(c,d)):'+i+'=='+j+' { BODY }'
        check('no projection',lib(law.replace('BODY','match e {refl=>refl;}')),False)
        proj='fn proj(p:(N,N)):N { match p { (a,b) => '+i+'; } } law eq(p:(N,N),q:(N,N),e:p==q):proj(p)==proj(q) {rewrite e; refl} '
        lifted=law.replace('BODY','eq((a,b),(c,d),e)')
        check('projection '+i,lib(proj+lifted))
        other='d' if j=='c' else 'c'
        check('wrong component',lib(proj+lifted.replace('=='+j+' {','=='+other+' {')),False)
if __name__=='__main__':main()
