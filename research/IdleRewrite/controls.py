from common import *
from itertools import product
def runset(tag,xs):
    data=[check(m,[x for k,x in xs]) for m in modes]
    for (key,s),rs in zip(xs,zip(*data)):
        parts=[r.split(' ',2) for r in rs]
        print(tag,key,''.join('+' if a[0]=='ok' else '-' if a[0]=='reject' else '?' for a in parts),[a[1] if len(a)>1 else '' for a in parts],[rs.index(r) for r in rs],flush=True)
def ix():
    base=(here/'indexed.yuta').read_text()
    for d,g in product(['','<- '],['a == a','b == b','n == n','Z == Z']):
        yield (d,g),base.replace('a == a',g).replace('<- ',d)
def hidden():
    s=(here/'hidden.yuta').read_text()
    for key,what in enumerate(['f(x) == f(x)','Z == Z','y == y','x == x']):
        for a in [' as h','']:
            yield (key,a),s.replace('f(x) == f(x)',what).replace(' as h',a)
def silent():
    s=(here/'silent.yuta').read_text()
    for goal in ['A == A','D == D']:
        yield goal,s.replace('A == A',goal)
def closure():
    for v in ['','once ','ghost ','erase ','index ']:
        for w in ['','once ','ghost ','erase ','index ']:
            yield (v,w),'Library Q { data N { Z; } fn id('+w+'e:Z == Z): Z == Z { e } fn go('+v+'e:Z == Z): N { rewrite id(e); Z } }'
if __name__=='__main__':
    for tag,xs in [('silent',silent()),('ix',ix()),('hidden',hidden()),('closure',closure())]:runset(tag,list(xs))
