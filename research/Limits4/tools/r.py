import sys,subprocess,tempfile,pathlib,concurrent.futures as cf,re
BIN=str(pathlib.Path.home()/'w/y/.lake/build/bin/yuta')
BASE="""data N { Z; S(N); }
data Never { }
data List[T] { Nil; Cons(T, List[T]); }
data B { T; F; }
data Vec[T](n: N) { VNil: Vec[T](Z); VCons(index n: N, T, Vec[T](n)): Vec[T](S(n)); }
data Fin(n: N) { FZ(index n: N): Fin(S(n)); FS(index n: N, Fin(n)): Fin(S(n)); }
data Le(a: N, b: N) { LZ(index b: N): Le(Z, b); LS(index a: N, index b: N, Le(a, b)): Le(S(a), S(b)); }
fn add(a: N, b: N): N { match a { Z => b; S(k) => S(add(k, b)); } }
"""
def one(c):
    head,_,body=c.partition('\n'); name,_,args=head.partition('|')
    src=body if re.match(r'\s*(Spec|Library|Impl|Proof) ',body) else 'Library M {\n'+BASE+body+'\n}'
    with tempfile.TemporaryDirectory() as d:
        p=pathlib.Path(d)/'C.yuta'; p.write_text(src)
        a=args.split() if args else []
        try: r=subprocess.run([BIN]+(['run',str(p),'--']+a[1:] if a[:1]==['--run'] else [str(p)]+a),capture_output=True,text=True,timeout=60); o=(r.stdout+r.stderr).strip(); rc=r.returncode
        except subprocess.TimeoutExpired: o='TIMEOUT';rc=-1
    return name,rc,o.replace(str(p),'C')
cs=[c for c in re.split(r'^## ',open(sys.argv[1]).read(),flags=re.M) if c.strip()]
for n,rc,o in cf.ThreadPoolExecutor(4).map(one,cs): print('OK ' if rc==0 else 'NO ',n.strip(),'|',' / '.join(o.split('\n'))[:380 if rc else 90])
