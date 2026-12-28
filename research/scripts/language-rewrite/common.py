from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'language-numbers'))
from run import *
from tests import native
modes=['RP','IR','FN','IRF']
def cli(m,*args,timeout=56):
    rc,o,e,t=run([exe(m),*args],timeout=timeout)
    return rc,(o+e).strip(),t
def check(m,src):
    if not (work/(m+'Check')).exists():
        if m=='FN':
            from build import copy
            copy(m)
        native('research/LanguageRewriteCases.lean','Check','yuta',m)
    f=work/(m+'Cases.txt')
    f.write_text('\n---\n'.join(src))
    rc,o,e,t=run([work/(m+'Check'),f])
    assert not rc,(m,rc,e[:300])
    rows=o.splitlines()
    assert len(rows)==len(src),(len(src),len(rows),o[:200])
    return rows
if __name__=='__main__':
    for f in sys.argv[1:]:
        for m in modes:
            rc,msg,t=cli(m,f)
            print(m,f,rc,msg[:380],flush=True)
