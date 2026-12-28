from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import sys
exe=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parents[3]/'.lake/build/bin/yuta'

def probe(name,body):
    p=Path(tmp)/'test.yuta'
    p.write_text('Library Probe { '+body+' }')
    r=run([str(exe),str(p)],text=True,capture_output=True,timeout=30)
    failure = name[0]=='type' and (name[-1] in ['reuse','ghost'] or
        (len(name)==3 and name[-1]!='index'))
    message = ('data Box holds a resource' if len(name)==3 else
               'does not use every value as declared') if failure else 'checked'
    assert r.returncode==int(failure) and message in r.stdout+r.stderr, (name,r)
    print(name,r.returncode,(r.stdout+r.stderr).replace(str(p),'test').strip()[:160])

with TemporaryDirectory() as tmp:
    for kind in ['data','type']:
        for mode in ['once','reuse','erase','ghost']:
            field='once' if mode in ['once','reuse'] else 'erase'
            probe((kind,mode),f'''{kind} Token {{ T; }} type Box {{ Wrap({field} Token); }}
               fn f({mode} x: Token): Box {{ Wrap(x) }}''')
        for mode in ['once','erase','index']:
            probe((kind,'wrapper',mode),f'''{kind} Token {{ T; }} data Box {{ Wrap({mode} Token); }}
              fn drop(reuse x: Box): Token {{ T }}''')
