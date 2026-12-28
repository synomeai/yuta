"""Exercise each observable use-pattern on an ordinary concrete type."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run

import sys

root=Path(__file__).resolve().parents[3]
exe=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else root/'.lake/build/bin/yuta'
rows=('index','erase','once','ghost','reuse')
words=('','E','L','EE','LE','LL')

def source(mode,w):
    fields=', '.join(('erase' if c=='E' else 'once')+' Bit' for c in w)
    ctor=f'Wrap({fields})' if w else 'Wrap'
    value='Wrap('+', '.join('x' for _ in w)+')' if w else 'Wrap'
    return f'''Library Probe {{
      data Bit {{ A; B; }}
      type Box {{ {ctor}; }}
      fn f({mode} x: Bit): Box {{ {value} }}
    }}'''

def main():
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/'probe.yuta'
        for m in rows:
            result=[]
            for w in words:
                path.write_text(source(m,w))
                p=run([str(exe),str(path)],text=True,capture_output=True,timeout=30)
                result.append(int(p.returncode==0))
                if p.returncode:
                    assert p.returncode==1 and 'does not use every value as declared' in p.stdout+p.stderr,(m,w,p)
                else:
                    assert p.stdout.strip()=='checked',(m,w,p)
                predicted={'index':not w,'erase':w=='E','once':w=='L',
                           'ghost':'L' not in w,'reuse':True}[m]
                assert predicted==result[-1],(m,w,p)
            print(m,result)
if __name__=='__main__':
    main()
