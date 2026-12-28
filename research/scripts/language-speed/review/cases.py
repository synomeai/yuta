from diff import pair, w, Path
import runpy, random, re

def invoke(*args,texts=()):
    for j,t in enumerate(texts):
        (w/f'{j}.yuta').write_text(t)
    a=[str(w/(x[1:]+'.yuta')) if str(x).startswith('$') else str(x) for x in args]
    return pair(group,a)

def source(t,*run):
    return invoke(*(['run','$0','--',*run] if run else ['$0']),texts=[t])

def load_part(path,stop):
    p=Path(path)
    env={'__file__':str(p.resolve())}
    exec(compile(p.read_text().split(stop)[0],path,'exec'),env)
    return env

group='limits'
tests=load_part('Tests/one_limits.py','def call(')
for good in [True,False]:
    for name,t,*rest in tests['ACCEPTED' if good else 'REFUSED']:
        if name=='shared normal forms': continue  # compare smaller depths below
        if not t.startswith(('Spec','Library')):
            t='Library M {\n'+tests['BASE']+'\n'+t+'\n}'
        run=rest[0] if good else rest[1:]
        code,out=source(t,*run)
        assert code==int(not good),(name,out)

group='search'
search=runpy.run_path('Tests/search.py')
invoke_globals=search['queue_cases'].__globals__
invoke_globals['yuta']=invoke
for f in ['queue_cases','offered_cases','pasted_cases','spec_cases','moved_cases','hidden_cases','proof_cases']:
    search[f]()
for seed in range(12):
    for f in ['compare_case','fill_case','exchange_case']:
        search[f](seed)

group='right'
# Only use the generator, without its directory creation or external runners.
p=Path('research/scripts/meaning-reread/recorded_search.py')
env={'random':random}
exec('R = random.Random'+p.read_text().split('R = random.Random')[1].split('def accepted')[0],env)
for i in range(48):
    kind,a,b=env['pair'](i)
    for t in [a,b]:
        source(t)
        source(t,'test')
        source(t.replace('run1(f)','run1(h)'))

group='mutate'
r=random.Random(12345)
for p in sorted(Path('Examples').glob('*.yuta')):
    t=p.read_text()
    names=list(re.finditer(r'\b[A-Za-z_][A-Za-z_0-9]*\b',t))
    for k in range(6):
        m=r.choice(names)
        new=r.choice(names)[0] if k<2 else ['?hole','bad@2','refl','未定義'][k-2]
        source(t[:m.start()]+new+t[m.end():])

group='versions'
a=next(a for a in __import__('bench').examples() if a[0]=='exchange')
move=Path(a[-1]).read_text()
for m in re.finditer('@2',move):
    for v in ['','@1','@3']:
        invoke(*a[:-1],'$0','--','live','A','B','C',texts=[move[:m.start()]+v+move[m.end():]])
