from run import *
import ast,runpy,collections,concurrent.futures as cf,re,traceback
class Serial:
    def __init__(self,*a,**kw): pass
    def __enter__(self): return self
    def __exit__(self,*a): pass
    def map(self,f,*args): return map(f,*args)
cf.ThreadPoolExecutor=Serial
seen=set()
lm=ROOT.parent/'LM/research/Limits2'
def call(cmd,**kw):
    args=list(map(str,cmd[1:]))
    assert Path(cmd[0]).name=='yuta'
    name=kw.get('name',' '.join(args).replace(str(ROOT)+'/','')[:125])
    seen.update(Path(x).resolve() for x in args if 'Examples/' in x)
    heavy=any('Codegen/Proof' in x for x in args)
    olddir=os.getcwd()
    try:
        os.chdir(kw.get('cwd',ROOT))
        a,m,b=[invoke(v,args,150 if heavy else kw.get('timeout',25),2048 if heavy else 1024,kw.get('input')) for v in ['WB','MN','L4']]
    finally: os.chdir(olddir)
    counts[a[0],m[0],b[0]]+=1
    kind=(args+[''])[0]
    if a[0]==m[0]==b[0]==0 and kind in ('run','exchange','compare','fill'): counts[kind]+=1
    codes=(a[0],m[0],b[0])
    if len(set(codes))!=1 or not set(codes)<={0,1,2}:
        print('DIFF',job,sum(v for k,v in counts.items() if isinstance(k,tuple)),name,codes,*[brief(x)[1][:120].replace('\n',' ') for x in [a,m,b]],flush=True)
    for v,x in [('WB',a),('MN',m)]:
        if x[0]==b[0] and x[1:3]!=b[1:3]:
            counts['text',v,str(x[0])]+=1
            if b[0]==0:print('TEXT',v,name,repr(brief(x)[1][:125]),repr(brief(b)[1][:125]),flush=True)
    return sp.CompletedProcess(cmd,a[0],*(x.decode() if kw.get('text') else x for x in a[1:3]))
sp.run=call
def cases():
    base=(D/'tools/r.py').read_text().split('BASE="""')[1].split('"""')[0]
    for path in sorted((D/'cases').glob('*.txt')):
        for c in re.split('^## ',path.read_text(),flags=re.M):
            if not c.strip():continue
            h,_,body=c.partition('\n')
            name,_,args=h.partition('|')
            text=body if re.match(r'\s*(Spec|Library|Impl|Proof) ',body) else 'Library M {\n'+base+body+'\n}'
            with tempfile.TemporaryDirectory(dir=TMP) as td:
                f=Path(td)/'C.yuta'
                f.write_text(text)
                a=args.split()
                desc=path.stem+' '+name.strip()
                call(['yuta',f],name=desc)
                if a: call(['yuta','run',f,'--',*a[1:]],name=desc+' run')
def examples():
    x=ROOT/'Examples'
    src=(ROOT.parent/'MN/research/Right/HintBench.py').read_text().split('def test(')[0]
    env={'__file__':str(D/'corpus.py'),'__name__':'source'}
    exec(src,env)
    for group in env['groups']:
        args=[('exchange' if n=='--exchange' else n) if n.startswith('--') else x/(n+'.yuta') for n in group]
        if any(isinstance(n,Path) and not n.exists() for n in args): print('missing',group);continue
        call(['yuta',*args],name=' '.join(group))
    for p in sorted(x.rglob('*.yuta')):
        if p not in seen: call(['yuta',p])
    print('covered',len(seen & set(x.rglob('*.yuta'))),len(set(x.rglob('*.yuta'))))
def three():
    for ln in (D/'THREE.txt').read_text().splitlines():
        if not ln or ln[0] in '# ':continue
        args=[lm/n if n.endswith('.yuta') else n for n in ln.split()]
        if args[0]=='--compare':args[0]='compare'
        if '--run' in args:args=['run',args[0],'--',*args[2:]]
        call(['yuta',*args],name=ln,timeout=8)
for job in sys.argv[1:] or ['one_limits','one','cases','examples','three']:
    counts=collections.Counter()
    print('start',job,flush=True)
    try:
        if job in ('one','one_limits'):
            p=ROOT/'Tests'/(job+'.py')
            class KeepGoing(ast.NodeTransformer):
                def visit_Assert(self,node):
                    return ast.If(ast.UnaryOp(ast.Not(),node.test),[ast.parse(f"print('WB expectation at {node.lineno}',flush=True)").body[0]],[])
            tree=ast.fix_missing_locations(KeepGoing().visit(ast.parse(p.read_text())))
            exec(compile(tree,str(p),'exec'),{'__name__':'__main__','__file__':str(p)})
        else:globals()[job]()
    except Exception:raise
    print(job,counts,flush=True)
