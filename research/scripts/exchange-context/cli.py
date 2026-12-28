"""Generate real programs for the three boundaries."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from itertools import product
import sys

exe=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else Path(__file__).resolve().parents[3]/'.lake/build/bin/yuta'
def call(*args):
    p=run([str(exe),*args],cwd=d,capture_output=True,text=True,timeout=45)
    return p.returncode,(p.stdout+p.stderr).strip()

def put(file,s):
    (d/file).write_text(s)

def impl(name,t):
    rows=' '.join(f'(A{i}, B{j}) => {t[2*i+j]};' for i,j in product(range(2),repeat=2))
    return f'''Impl {name} : Join {{
      data Left {{ A0; A1; }}
      data Right {{ B0; B1; }}
      fn see(a,b) {{ match (a,b) {{ {rows} }} }}
    }}'''

def case(spec,a,b):
    put('spec',spec)
    put('a',a)
    put('b',b)
    for file in ['a','b']:
        assert call('spec',file)==(0,'checked')
    args=('spec','a','--','spec','b')
    code,out=call('compare',*args)
    assert code==0 and out.startswith('equivalent'),out
    code,out=call('exchange',*args)
    assert code==1,out
    if spec.startswith('Spec Join'):
        assert all(law in out for law in ['law movedLeft','law movedRight','law see_same',
                   'SameLeft(a, a_new)','SameRight(b, b_new)','see(a, b) == see@2(a_new, b_new)']),out
        put('move',"""Impl Move : Exchange {
          use Old; use New@2;
          data SameLeft(a: Left,b: Left@2) { P0: SameLeft(A0,A0); P1: SameLeft(A1,A1); }
          data SameRight(a: Right,b: Right@2) { Q0: SameRight(B0,B0); Q1: SameRight(B1,B1); }
          fn moveLeft(a) { match a { A0 => A0; A1 => A1; } }
          fn moveRight(b) { match b { B0 => B0; B1 => B1; } }
        }""")
        code,out=call('exchange',*args,'--','move')
        assert code==1 and out.startswith('unfinished') and 'Exchange.see_same' in out,out
        print('xor -> or: unfinished')
        put('b',impl('New','LHHL'))
        code,out=call('exchange',*args,'--','move')
        assert code==0 and out.endswith('exchangeable') and 'law see_same' in out,out
        print('xor -> xor: exchangeable')
    else:
        # The part of a base goes where the base goes.
        assert 'fn movePart(index b: Base, s: Part(b)): Part@2(moveBase(b));' in out,out
        print(out)
        put('b',a.replace('Impl Old','Impl New'))
        assert call('spec','b')==(0,'checked')
        code,out=call('exchange',*args)
        assert code==1 and 'Part@2(moveBase(b))' in out,out
        print('identical fibres',out)

with TemporaryDirectory() as tmp:
    d=Path(tmp)
    case('Spec Join { data Bit { L; H; } data Left; data Right; fn see(a: Left,b: Right): Bit; }',
         impl('Old','LHHL'),impl('New','LHHH'))
    case('Spec Fibre { data Bit { L; H; } data Base; data Part(b: Base); fn see(b: Base,p: Part(b)): Bit; }',
         '''Impl Old : Fibre { data Base { A; } data Part(b: Base) { X: Part(A); Y: Part(A); }
         fn see(b,p) { match p { X => L; Y => H; } } }''',
         '''Impl New : Fibre { data Base { A; B; } data Part(b: Base) { X: Part(A); Y: Part(B); }
         fn see(b,p) { match p { X => L; Y => H; } } }''')
    for expr in ['Pair(t,t)','Pair(t,U)','Pair(U,U)']:
        put('r',f'''Library Budget {{ type Token {{ U; }} type Both {{ Pair(Token,Token); }}
          fn move(once t: Token): Both {{ {expr} }} }}''')
        code,out=call('r')
        if expr=='Pair(t,U)':
            assert code==0 and out=='checked'
        else:
            assert code==1 and 'once' in out and 'exactly once' in out,out
        print(expr,code)
    for expr in ['Pair(t,U)','Pair(U,U)','Pair(t,t)']:
        put('branch',f'''Library Branch {{
          data Bit {{ L; H; }}
          type Token {{ U; }}
          type Both {{ Pair(Token,Token); }}
          fn move(b: Bit,once t: Token): Both {{
            match b {{ L => Pair(U,t); H => {expr}; }}
          }}
        }}''')
        code,out=call('branch')
        if expr=='Pair(t,U)':
            assert code==0 and out=='checked',out
        else:
            assert code==1 and 'b = H' in out and 'exactly once' in out,out
        print('branch',expr,code)
