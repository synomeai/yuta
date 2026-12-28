"""Run the old boundary programs through both readers and compare the kernel bodies."""
from build import copy
from tests import *
from collections import Counter
f=root.parent/'MN/Tests/one_limits.py'
ns={'__file__':str(f)}
exec(f.read_text().split('with concurrent.futures.ThreadPoolExecutor')[0],ns)
cases=[]
for kind in ['ACCEPTED','REFUSED']:
    for name,prog,*_ in ns[kind]:
        src=prog if prog.startswith(('Spec','Library')) else 'Library M {\n%s\n%s\n}'%(ns['BASE'],prog)
        cases.append((name,src))
copy('MN')
src=work/'Old.lean'
text=(root/'research/LanguageRewriteCases.lean').read_text()
text=text.replace('import Yuta.Surface.Approval','import Yuta.Surface.Approval\nimport Yuta.Surface.Print')
text=text.replace('let mut bodies := []','let mut bodies := [((String.intercalate "\\n" (ms.map Surface.Module.text)).replace "\\n" " ")]')
src.write_text(text)
bins=[native(src.relative_to(root),'Old','yuta',m) for m in ['MN','NN']]
counts=Counter()
for i in range(0,len(cases),16):
    batch=cases[i:i+16]
    path=work/'old.txt'
    path.write_text('\n---\n'.join(s for _,s in batch))
    outputs=[]
    for b in bins:
        rc,o,e,t=run([b,path])
        assert not rc and len(o.splitlines())==len(batch),(i,rc,e[:180])
        outputs.append(o.splitlines())
    for (name,_),a,b in zip(batch,*outputs):
        status=lambda s:'ok' if s.startswith('ok ') else 'other'
        counts[status(a),status(b),a==b]+=1
        if a.startswith('ok ') and a!=b:print('CHANGE',name,a[:95],b[:95])
print('old',len(cases),counts)
