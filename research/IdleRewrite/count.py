"""Count distinct warning sites in the IR tree and the test programs."""
from common import *
import re
from collections import Counter
E=work/'IR/Examples'
def groups():
    for p in sorted(E.glob('*.yuta')):
        if 'rewrite ' in p.read_text():yield [p]
    for sub,variants in dict(Bounded=['Spec Rotation Proof History Client','Spec Line History Client','Spec Halves History Client'],
      Box=['Spec Twice Client'],Codegen=['Spec Direct Proof'],Frame=['Spec Direct','Spec Routed'],
      Lexer=['Spec Direct Proof'],Loans=['Spec Shelf Promises Client','Spec Slips Promises Client'],
      Machine=['Spec Counter'],Queue=['Spec Chain Client','Spec Tagged Client'],Sort=['Spec Direct Order'],
      Parser=['Grammar Action Sets Lookahead Spec '+lang+' '+way+' '+way+'Proof' for lang in ['Brackets','Yuta YutaSets Syntax YutaAction'] for way in ['Descent','Machine']]).items():
        for names in variants:yield [E/sub/(x+'.yuta') for x in names.split()]
    yield [E/(x+'.yuta') for x in 'Word/Word Word/Bytes Outside/System Outside/Tool Outside/World Copy/Wanted Outside/Careful Copy/Copy Copy/Safe'.split()]
    yield ['exchange',E/'Queue/Spec.yuta',E/'Queue/Chain.yuta','--',E/'Queue/Spec.yuta',E/'Queue/Tagged.yuta','--',E/'Queue/Move.yuta']
def examples():
    seen=set();idle=set()
    hits={p:len(re.findall(r'\brewrite\b',re.sub('//.*','',p.read_text()))) for p in E.rglob('*.yuta')}
    print('rewrite',sum(bool(n) for n in hits.values()),'files',sum(hits.values()),'sites')
    for files in groups():
        rc,o,t=cli('IR',*files)
        print(files[-1].relative_to(E),rc,t,o[:210],flush=True)
        if not rc:seen.update(x for x in files if isinstance(x,Path))
        idle.update(re.findall(r'warning: (.*?:\d+:\d+): this rewrite',o))
    missing=[x.name for x,n in hits.items() if n and x not in seen]
    print('examples',len(idle),sorted(idle),'missing',missing)
def limits():
    f=work/'IR/Tests/one_limits.py'
    ns={'__file__':str(f)}
    exec(f.read_text().split('with concurrent.futures.ThreadPoolExecutor')[0],ns)
    for kind in ['ACCEPTED','REFUSED']:
        got=0
        for name,prog,*_ in ns[kind]:
            if 'rewrite ' not in prog:continue
            src=prog if prog.startswith(('Spec','Library')) else 'Library M {\n%s\n%s\n}'%(ns['BASE'],prog)
            path=work/'limits.yuta';path.write_text(src)
            rc,o,t=cli('IR',path)
            count=o.count('this rewrite leaves')
            if count:print(kind,name,rc,count,flush=True)
            got+=count
        print(kind,'warning total',got,flush=True)
if __name__=='__main__':
    limits()
    examples()
