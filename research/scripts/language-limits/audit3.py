"""Run the MN-only surface probes in sequence. Indexed3.lean is run separately."""
import re
from lab3 import *
import clash3,consume3,allocator3,rec3,types3,links3,names3
from forms import nested,as_eq

def audit():
    rows=re.findall(r'^\|([A-Z][0-9]+[a-z]?)\|未対応\|',(ROOT/'research/LanguageRefusalsResult.md').read_text(),re.M)
    summary=(ROOT/'research/LanguageLimitsResult3.md').read_text().split('[拒否表]')[0]
    ids=re.findall(r'\b[A-Z][0-9]+[a-z]?\b',summary)
    assert len(rows)==26 and sorted(rows)==sorted(ids),(rows,ids)
    print('26 distinct refusals')
    for x in ['Impossible','Discard','DirectMatch','IndexedRewrite']:
        assert summary.count(x)==1
        check(x,sample(x),False)
    proof=sample('IndexedRewrite')
    for s in [proof.replace('test(v:', 'test(i:N,v:').replace('R(Z)','R(i)'),
              proof.replace('rewrite e; refl','match e { refl=>refl; }')]:
        check('changing the index or proof alone',s,False,value='type mismatch')
    for label,x in [('nested-index',nested),('as-equation',as_eq)]:
        check(label+' reduced',x)
    for part in [clash3,consume3,allocator3,rec3,types3,links3,names3]:
        print('---',part.__name__,flush=True)
        part.main()
    print('all surface probes passed')
if __name__=='__main__':audit()
