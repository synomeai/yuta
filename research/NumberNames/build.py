"""Use private copies. On macOS cp -c shares unchanged blocks."""
from run import *
import re
def copy(m):
    src=root if m=='NN' else root.parent/m
    d=work/m
    if not (d/'.lake/build').is_dir():
        (d/'.lake').mkdir(parents=True,exist_ok=True)
        cp=['cp','-cR' if sys.platform=='darwin' else '-R']
        sp.run([*cp,*[src/f for f in ['Yuta','Tests','Examples','lakefile.toml','lake-manifest.json','lean-toolchain']],d],check=True)
        sp.run([*cp,src/'.lake/build',d/'.lake'],check=True)
    return d
def do(m,args):
    rc,o,e,t=run(args,cwd=work/m)
    print(m,*args[:4],rc,t,(o+e)[-300:] if rc==0 else (o+e)[-1250:],flush=True)
    return rc
def build(m):
    d=copy(m)
    if m=='NN':
        for target in ['round-trip','one-parser','Tests.OneLexer']:
            if do(m,['lake','build',target]):return
        do(m,['lake','build','round-trip','one-parser'])
        return
    seen={}
    def visit(mod):
        if mod in seen:return seen[mod]
        f=d/(mod.replace('.','/')+'.lean')
        if not f.exists():return False
        deps=[visit(n) for n in re.findall(r'^import ([.\w]+)',f.read_text(),re.M)]
        diff=mod in ['Yuta.Surface.Parse','Yuta.Surface.Terms','Yuta.Surface.World'] or any(deps)
        if diff and do(m,['lake','build',mod+':olean']):raise SystemExit(mod)
        seen[mod]=diff
        return diff
    visit('Yuta.Surface.Main')
    for i in range(4):
        if not do(m,['lake','build','yuta']):return
    raise RuntimeError(m)
if __name__=='__main__':
    for m in sys.argv[1:]:build(m)
