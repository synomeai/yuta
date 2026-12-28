"""Reusable driver for the independent experiments. Run at the checkout root."""
from run import *
A = ROOT
CASES = A/'research/scripts/world-allocator/cases'
ALLOC = A/'Examples/Allocator'
def sample(name):
    return (CASES/(name+'.yuta')).read_text()
def check(tag, texts, ok=True, args=(), value=None, sec=10):
    if isinstance(texts,str): texts=[texts]
    with tempfile.TemporaryDirectory(dir=TMP) as td:
        files=[]
        for i,s in enumerate(texts):
            f=Path(td)/f'Input{i}.yuta'
            f.write_text(s)
            files.append(f)
        cmd=['run',*files,'--',*args] if args else files
        c,msg,t,m=brief(invoke('MN',cmd,sec,1536))
        msg=msg.replace(td+'/','')
    print(tag,c,msg.split('\n')[0][:170],t,flush=True)
    if c!=int(not ok) or (value is not None and value not in msg):
        raise AssertionError((tag,c,msg[:1200]))
    return msg
if __name__=='__main__':
    from build import tool
    os.environ['LEAN_PATH']=str(ROOT.parent/'MN/.lake/build/lib/lean')
    result=brief(invoke('MN',[D/sys.argv[1]],100,1800,exe=tool/'bin/lean'))
    print(result[1])
    sys.exit(result[0])
