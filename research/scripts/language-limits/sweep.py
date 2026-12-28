"""Run the source generators only. Never run their external drivers."""
from run import *
import random, collections
sys.path.append(str(ROOT.parent/'LM/research/Limits2'))
import generate as g,waiting,usage,rec
def generated():
    for gen in [g.u5, waiting.waiting, usage.u3, usage.modes]:
        for k,s,args in gen():
            yield gen.__name__,k,s,args
    for k,s in rec.cases.items():
        for n in [0,1,2,5,8]:
            yield 'rec',k+':'+str(n),g.program(s),['--run','f',*rec.args(k,n)]
    r=random.Random(438)
    for i in range(512):
        w=r.choice(['w','match w { K(q) => K(q); }'])
        h=r.choice(['add(a,Z) == b','a == b','add(a,Z) == add(a,Z)'])
        t=r.choice(['h','rewrite h; refl','let u = h; u','refl'])
        for j in range(r.randrange(1,4)):
            x=r.choice(['w','a','b','add(a,Z)','c'])
            if x=='w': t=f'match w {{ K(y{j}) => {{ {t} }}; }}'
            else: t='match '+x+r.choice(['',' as e'+str(j)])+' { Z => { '+t+' }; S(z'+str(j)+') => { '+t+' }; }'
        rhs=r.choice(['Z','b','add(b,Z)'])
        a=r.choice(['',' as p'])
        body=f'law f(a:N,b:N,c:N,w:W(S(a),S({rhs})),h:{h}):{h} {{ match {w}{a} {{ K(k) => {{ {t} }}; }} }}'
        yield 'nested',i,g.program(g.ADD+g.W+body),[]
    env={'random':random}
    src=(ROOT.parent/'MN/research/Right/recorded_search.py').read_text()
    exec(src[src.index('R = random.Random'):src.index('def accepted(')],env)
    for i in range(256):
        k,s,u=env['pair'](i)
        for x in [s,u]: yield 'recorded',k+str(i),x,['--run','test']
def main():
    counts=collections.defaultdict(collections.Counter)
    for i,(group,k,s,args) in enumerate(generated()):
        def run(a):
            out=[brief(invoke(v,a,4,512,s)) for v in ('WB','MN','L4')]
            c=tuple(x[0] for x in out)
            counts[group+' '+a[0]][c]+=1
            if c[-1] and 0 in c or not set(c)<={0,1,2}:
                print('CHECK',i,k,c,s,[x[1][:120] for x in out],flush=True)
            if not c[-1] and any(x[0]==0 and x[1]!=out[-1][1] for x in out[:2]):
                print('TEXT',i,k,[x[1][:100] for x in out],flush=True)
            return out
        out=run(['/dev/stdin'])
        if args and any(x[0]==0 for x in out):
            out=run(['run','/dev/stdin','--',*args[1:]])
            if group=='rec' and not out[-1][0] and out[-1][1]!=rec.expected(k.split(':')[0],int(k.split(':')[1])):
                print('VALUE',i,k,out[-1],flush=True)
        if i%100==0: print('at',i,flush=True)
    for k,c in counts.items(): print(k,c)
if __name__=='__main__': main()
