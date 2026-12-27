from common import *
def trial(tag,src,others=[]):
    p=work/'search.yuta';p.write_text(src)
    for m in modes:
        old=cli(m,*others,p)
        rc,text,t=cli(m,'fill',*others,p)
        result='-'
        if not rc:
            q=work/'out.yuta';q.write_text((src.split('Proof P : S for I')[0] if tag=='early' else '')+text)
            result=cli(m,*others,q)[:2]
        print(tag,m,old[0],rc,repr(result)[:180],text[-200:].replace('\n',' '),flush=True)
trial('queue','Library T { use Queue; law q: close(put(start, A)) == Held(End, A) { ?it } }',[work/'IR/Examples/Queue/Spec.yuta'])
trial('hole',(here/'hole.yuta').read_text())
trial('early',(here/'early.yuta').read_text().replace('law same(e) { refl }','law same(e) { ?p }'))
trial('var',(here/'variable.yuta').read_text().replace('{ refl }','{ ?p }'))
trial('opaque',(here/'opaque.yuta').read_text().replace('{ refl }','{ ?p }'))
trial('open','Library T { data N { Z; S(N); } law go(a:N,b:N,e:a == b): S(a) == S(b) { ?p } }')
