"""Prototype keys after resolution. Independently check each selected result."""
from lab3 import *
import re
from dataclasses import dataclass

@dataclass(frozen=True)
class Key:
    owner:str
    name:str
    params:tuple=()      # already computed or normalized in the caller
    slots:tuple=()       # identities of captured binders, not their spelling

def lookup(table,key):
    rows={v for k,v in table if k==key}
    if len(rows)!=1:raise ValueError('unknown or ambiguous')
    return next(iter(rows))

def reject(table,key):
    try:lookup(table,key)
    except ValueError:return
    raise AssertionError(key)

def exchange():
    path=D/'more'
    old,new=[path/(s+'.yuta') for s in ['old','version']]
    table=[]
    for f,suffix in [(old,''),(new,'@2')]:
        s=f.read_text()
        mod=re.search(r'Spec (\w+)',s)[1]+suffix
        for fam,ctor,ty in re.findall(r'data (\w+) \{ (\w+)\((\w+)\);',s):
            table.append((Key(mod,ctor,(ty+suffix,)),fam+suffix))
    src=(path/'move.yuta').read_text()
    def tryit(s,ok,why=''):
        with tempfile.TemporaryDirectory(dir=TMP) as td:
            file=Path(td)/'move.yuta'
            file.write_text(s)
            rc,msg,*_=brief(invoke('MN',['exchange',old,'--',new,'--',file],12,1024))
            print('exchange',rc,msg.replace(td+'/','')[:155])
            assert rc==int(not ok) and why in msg
    tryit(src,False,'Zero was not translated for these fields')
    head=re.search(r'match (([\w@]+)\.(\w+)\(([^)]+)\))',src)
    owner,ctor,arg=head.groups()[1:]
    # The witness type of the field comes from its defining module.
    assert arg=='I@2.X' and 'data T { X;' in new.read_text()
    key=Key(owner,ctor,('T@2',))
    reject(table,Key(owner,ctor,('T',)))
    reject(table+[(key,'Other')],key)
    def typed(ty):return src.replace(head[0],'let q:'+ty+' = '+head[1]+'; match q')
    tryit(typed(table[0][1]),False)
    assert lookup(table[::-1],key)==lookup(table,key)
    tryit(typed(lookup(table,key)),True,'exchangeable')

def main():
    exchange()
    base='Library M { data N { Z; S(N); } '
    key=Key('M.test','lambda',('N','N'),(0,))
    table=[(key,'outer'),(Key('M.test','lambda',key.params,(1,)),'inner')]
    reject(table,Key('M.test','lambda',key.params,(2,)))
    for k,arg in table:
        # Alpha-renamed syntax for two source occurrences with different captures.
        row='fn test(outer:N):N {let inner=Z; let f:N->N=fn(x){match x {Z=>'+lookup(table,k)+'; S(j)=>j;}}; f(Z)}'
        msg=check('capture '+arg,base+row+' }',args=['test','S(Z)'])
        assert msg==('S(Z)' if arg=='outer' else 'Z')
    check('old lambda',(D/'more/inside-fn.yuta').read_text(),args=['test'],value='Z')
    table=[(Key('M','Box',(arg,)),name) for arg,name in [('N','Box[N]'),('B','Box[B]')]]
    reject(table,Key('M','Box',('T',)))
    fields=','.join(lookup(table[::-1],k) for k,_ in table)
    code=base+'data Box[A]{Put(A);} data B{Yes;} fn f:('+fields+'){(Put(Z),Put(Yes))} }'
    check('render',code,args=['f'],value='(Put(Z), Put(Yes))')
    check('different parameter',code.replace('Box[B]','Box[N]'),False)
    # Q8. Keep a closed representation under a binder. Compare with the
    # already-supported inline form, with both a right and wrong proof.
    mat='match n { Z=>Z; S(k)=>k; }'
    for helper,call in [('',mat),('fn pred(n:N):N {'+mat+'} ','pred(n)')]:
        decl=base+helper+'fn f(h:(n:N)-> ('+call+')==Z):N {Z}'
        check('under binder',decl+' }')
        check('false branch proof',decl+' fn g:N {f(fn(n){refl})} }',False)
if __name__=='__main__':main()
