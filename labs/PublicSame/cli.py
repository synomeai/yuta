"""Finite public-interface experiments. Build the current yuta before running."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from itertools import product
import sys
sys.dont_write_bytecode=True
from exhaust import distinguish,valid

root = Path(__file__).resolve().parents[2]
exe = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else root/'.lake/build/bin/yuta'
spec = """Spec M {
  data Bit { L; H; }
  data State;
  fn begin: State;
  fn step(s: State, x: Bit): State;
  fn out(s: State): Bit;
  law initial: out(begin) == L;
}
"""
def impl(name, outputs, step):
    states=' '.join(f'S{i};' for i in range(len(outputs)))
    rows=' '.join(f'(S{i}, {bit}) => S{step[i][j]};' for i,j in product(range(len(outputs)),range(2)) for bit in ['LH'[j]])
    show=' '.join(f'S{i} => {b};' for i,b in enumerate(outputs))
    return f"""Impl {name} : M {{
  data State {{ {states} }}
  fn begin {{ S0 }}
  fn step(s, x) {{ match (s, x) {{ {rows} }} }}
  fn out(s) {{ match s {{ {show} }} }}
}}
Proof Good{name} : M({name}) {{ law initial {{ refl }} }}
"""
def migration(move, pairs):
    ctrs=' '.join(f'P{i}{j}: SameState(S{i}, S{j});' for i,j in pairs)
    targets=' '.join(f'S{i} => S{j};' for i,j in enumerate(move))
    return f"""Impl Move : Exchange {{
  use A; use B@2;
  data SameState(a: State, b: State@2) {{ {ctrs} }}
  fn moveState(s) {{ match s {{ {targets} }} }}
}}
"""

def cli(*args):
    p=run([str(exe),*args],cwd=tmp,capture_output=True,text=True,timeout=45)
    return p.returncode,(p.stdout+p.stderr).strip()

def put(name,text):
    (tmp/name).write_text(text)

def observe(name, expr):
    put('p.yuta',f'Spec P {{ use M; fn observe: Bit {{ out({expr}) }} }}')
    return cli('m.yuta',name+'.yuta','p.yuta','--','observe')

def probe(left,right):
    cmd=['lake','env','lean','--run','Tests/PublicSame_Probe.lean']
    paths=[str(tmp/f) if f!='--' else f for f in left+['--']+right]
    p=run(cmd+paths,cwd=root,text=True,capture_output=True,timeout=60,check=True)
    return p.stdout.strip()

def example(label,old,new,move,pairs):
    put('a.yuta',impl('A',*old))
    put('b.yuta',impl('B',*new))
    put('move.yuta',migration(move,pairs))
    compare=cli('compare','m.yuta','a.yuta','--','m.yuta','b.yuta')
    args=('exchange','m.yuta','a.yuta','--','m.yuta','b.yuta')
    if label=='identity':
        code,obligations=cli(*args)
        assert code==1 and obligations=="""Spec Exchange {
  use M;
  use M@2;
  data SameState(a: State, b: State@2);
  fn moveState(s: State): State@2;
  law movedState(s: State): SameState(s, moveState(s));
  law begin_same: SameState(begin, begin@2);
  law step_same(s: State, s_new: State@2, s_same: SameState(s, s_new), x: Bit): SameState(step(s, x), step@2(s_new, x));
  law out_same(s: State, s_new: State@2, s_same: SameState(s, s_new)): out(s) == out@2(s_new);
}""",obligations
    v=cli(*args,'--','move.yuta')
    answers=[observe(name,expr) for expr in ['begin','step(begin,H)'] for name in 'ab']
    assert compare[0]==0 and compare[1].startswith('equivalent'),compare
    assert answers==[(0,m[0][i]) for fresh in (True,False) for m in (old,new)
                     for i in [0 if fresh else m[1][0][1]]],answers
    ok=valid(old,new,move,set(pairs))
    if ok:
        assert v[0]==0 and 'exchangeable' in v[1].splitlines(),v
        assert all('law '+law in v[1] for law in ('movedState','begin_same','step_same','out_same')),v
    else:
        assert v[0]==1 and v[1].startswith('unfinished'),v
    word=distinguish(old,new)
    assert word==('H' if label=='delayed' else None)
    if label=='identity':
        ours=['m.yuta','a.yuta']
        assert probe(ours,ours)=='same'
        put('hidden','Spec Hidden { use M; fn copy: Bit { out(begin) } }')
        result=probe(ours,ours+['hidden'])
        print('extra library',result)
        assert result.startswith('different lookup'),result
        put('other',impl('A','LH',[(0,0),(1,1)]))
        assert probe(ours,['m.yuta','other'])=='unknown'
    print(label,'equivalent',word,answers,'exchangeable' if ok else 'unfinished')

with TemporaryDirectory() as folder:
    tmp=Path(folder)
    put('m.yuta',spec)
    singleton=('L',[(0,0)])
    stranded=('LH',[(0,0),(1,1)])
    reachable=('LH',[(0,1),(1,1)])
    assert cli('compare','m.yuta','--','m.yuta')[1].startswith('equivalent')
    example('delayed',reachable,singleton,[0,0],[(0,0),(1,0)])
    example('unreachable',stranded,singleton,[0,0],[(0,0),(1,0)])
    example('reverse',singleton,stranded,[0],[(0,0)])
    example('wrongMove',reachable,reachable,[1,0],[(0,0),(1,1)])
    example('identity',reachable,reachable,[0,1],[(0,0),(1,1)])
    example('overbroad',reachable,reachable,[0,1],list(product(range(2),repeat=2)))
    example('alias',singleton,('LL',[(1,0),(0,1)]),[0],[(0,0),(0,1)])
    weak='Spec One { data Bit { L; H; } fn f(x: Bit): Bit; }'
    strong=weak[:-1]+'law low(x: Bit): f(x) == L; }'
    put('weak',weak)
    put('strong',strong)
    put('a','Impl A : One { fn f(x) { L } }')
    put('b','Impl B : One { fn f(x) { L } } Proof Good : One(B) { law low(x) { refl } }')
    put('m','Impl Move : Exchange {}')
    # Equal bodies discharge f_same directly. Different bodies still need a proof.
    put('other','Impl A : One { fn f(x) { H } }')
    for args, status, marker in [
        (('compare','weak','--','strong'), 0, 'weaker:'),
        (('compare','weak','a','--','strong','b'), 1, 'undecided'),
        (('exchange','weak','a','--','strong','b'), 0, 'exchangeable'),
        (('exchange','weak','a','--','strong','b','--','m'), 0, 'exchangeable'),
        (('exchange','weak','other','--','strong','b'), 1, 'law f_same'),
        (('exchange','weak','other','--','strong','b','--','m'), 1, '⊢ H == L'),
    ]:
        code,out=cli(*args)
        assert code==status and marker in out,(args,code,out)
        print(args,marker)
