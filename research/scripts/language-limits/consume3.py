"""Small continuation generator. Arguments are already resolved, with fresh locals.
The backend always checks the complete resulting term on MN.
"""
from lab3 import *
import re

def consume(subject,typ,arms,result,indices=(),moved=()):
    # entries are (local, type under earlier binders, actual)
    tel=[('index ',*e) for e in indices]+[('once ','scrut',typ,subject)]+[
        ('once ',*e) for e in moved]
    params=', '.join(m+x+':'+a for m,x,a,v in tel)
    xs=', '.join(x for m,x,a,v in tel)
    vs=', '.join(v for m,x,a,v in tel)
    return (f'let once cont:type ({params}) -> {result} = fn({xs}) '+
            '{ match scrut { '+arms+' } }; cont('+vs+')')

def discard(src,x,ty,body,result):
    # Only an unindexed, locally declared data with nullary constructors.
    m=re.search(r'\bdata\s+'+re.escape(ty)+r'\s*\{([^{}]*)\}',src)
    if not m: return None
    ctors=[c.strip() for c in m[1].split(';') if c.strip()]
    if not ctors or not all(c.isidentifier() for c in ctors): return None
    return consume(x,ty,' '.join(f'{c} => {body};' for c in ctors),result)

def focus(src,ty,neutral):
    # Only in proof search. The projected goal must pass in every branch.
    m=re.search(r'\bdata\s+'+re.escape(ty)+r'\s*\{([^{}]*)\}',src)
    if not m:return None
    cs=[c.strip() for c in m[1].split(';') if c.strip()]
    if len(cs)!=1 or not cs[0].isidentifier():return None
    return 'match '+neutral+' { '+cs[0]+' => refl; }'

def main():
    s=sample('Discard')
    token='let _ = finish(t); Done'
    def drop(x): return s.replace(token,x)
    check('wildcard',s,False)
    check('unused linear binder',s.replace('let _','let once _'),False)
    check('wildcard does not force',drop('match finish(t) { _ => Done; }'),False)
    check('cannot drop a resource',drop('let _ = t; Done'),False)
    assert discard(s,'t','T','Done','U') is None
    val=discard(s,'finish(t)','U','Done','U')
    check('strict',drop(val),args=['drop','T'],value='Done')
    check('no double spending',drop(val.replace('Done => Done','Done => finish(t)')),False)
    check('open computation',drop(val).rstrip()[:-1]+' law eq(t:T):drop(t)==Done { refl } }',False)
    law=' law eq(t:T):drop(t)==Done { '+focus(s,'U','finish(t)')+' } }'
    check('close proof',drop(val).rstrip()[:-1]+law)
    two=s.replace('Done;', 'Done; More;',1)
    assert focus(two,'U','finish(t)') is None
    check('two tags',two.replace(token,discard(two,'finish(t)','U','Done','U')),args=['drop','T'],value='Done')
    d=sample('DirectMatch')
    mat='match put(n, k) { R(j, h) => h; }'
    check('direct',d,False)
    check('name only',d.replace(mat,'let r = put(n,k); match r { R(j,h) => h; }'),False)
    def body(arms='R(j,h) => h;',r='K(i)',extra=()):
        return consume('put(n,k)','R(i)',arms,r,[('i','N','n')],extra)
    fixed=d.replace(mat,body())
    check('dependent',fixed,args=['next','S(Z)','K(S(Z))'],value='K(S(Z))')
    check('duplicate k',d.replace(mat,body('R(j,h) => k;')),False)
    pair=d.replace('k: K(n)): K(n)','k: K(n), q:K(n)): (K(n),K(n))')
    check('bad capture',pair.replace(mat,body('R(j,h) => (h,q);','(K(i),K(i))')),False)
    good=body('R(j,h) => (h,u);','(K(i),K(i))',[('u','K(i)','q')])
    check('movable context',pair.replace(mat,good),args=['next','Z','K(Z)','K(Z)'],value='(K(Z), K(Z))')
    check('double h',pair.replace(mat,good.replace('(h,u)','(h,h)')),False)
    # T14. Keep the term binder; substitute only in the subsequent annotation.
    v='Library M { data N { Z; S(N); } data V(n:N){ C(n:N):V(S(n)); } fn f(a:N):V(S(a)) { let b = S(a); let x:V(b) = C(a); x } }'
    check('let before',v,False)
    check('let value',v.replace('x:V(b)','x:V(S(a))'),args=['f','Z'],value='C(Z)')
if __name__=='__main__':main()
