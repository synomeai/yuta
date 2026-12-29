from common import *
def trial(tag,src,others=[]):
    p=work/'search.yuta';p.write_text(src)
    for m in modes:
        old=cli(m,*others,p)
        rc,text,t=cli(m,'fill',*others,p)
        result='-'
        if not rc:
            # fill prints only the modules it supplies. Retain the other inputs.
            if tag in ('early','hole'):
                text=src.split('Proof P : S(I)')[0]+text+'\n'+('Spec L '+src.split('Spec L ')[1] if tag=='hole' else '')
            if tag=='opaque':text=src.split('Spec L')[0]+text
            q=work/'out.yuta';q.write_text(text)
            result=cli(m,*others,q)[:2]
        print(tag,m,old[0],rc,repr(result)[:180],text[-200:].replace('\n',' '),flush=True)
if 'quick' not in sys.argv:trial('queue','Spec Request { use Queue; } Proof T : Request { use Queue; law q: close(put(start, A)) == Held(End, A) { ?it } }',[work/'IR/Examples/Queue/Spec.yuta'])
trial('hole',(here/'hole.yuta').read_text())
trial('early',(here/'early.yuta').read_text().replace('law same(e) { refl }','law same(e) { ?p }'))
trial('var',(here/'variable.yuta').read_text().replace('{ refl }','{ ?p }'))
trial('opaque',(here/'opaque.yuta').read_text().replace('{ refl }','{ ?p }'))
trial('open','Spec Nat { data N { Z; S(N); } } Proof T : Nat { law go(a:N,b:N,e:a == b): S(a) == S(b) { ?p } }')
