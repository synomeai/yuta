"""Lower a discovered binary plan to yuta tables and a Lean wiring proof."""
from itertools import product
from pathlib import Path
from subprocess import run, check_output
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
from b32h_plan import Problem, equal

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT/'.lake/build/bin'
DEST = ROOT/'Examples/B32/Plan'
LEAN = ROOT/'research/PlannedCircuit.lean'
BIT = ('Low','High')


def lower(p,t):
    # Deduplicate the local tables. Keep one invocation per tree node.
    tables = {}
    def visit(node):
        if isinstance(node,int):
            assert p.codes[node] == {0:0,node:1}
            return node,chr(97+node.bit_length()-1)
        left,x = visit(node[0])
        right,y = visit(node[1])
        m = left | right
        tab = {}
        for i,j in p.codes[m].items():
            key = p.codes[left][i&left],p.codes[right][i&right]
            z = p.table[i] if m==p.full else j
            assert tab.setdefault(key,z)==z
        assert len(tab)==4
        code = tuple(tab[k] for k in product(range(2),repeat=2))
        name = tables.setdefault(code,'gate'+str(len(tables)))
        return m,(name,x,y)
    mask,expr = visit(t)
    assert mask==p.full
    return tables,expr


def spec(tables):
    lines = ['Spec Plan {','  inductive Bit { Low; High; }','  inductive Pair { Both(Bit, Bit); }']
    lines.extend(f'  fn reuse {n}(linear p: Pair): Bit;' for n in tables.values())
    for tab,name in tables.items():
        for k,(x,y) in enumerate(product(BIT,repeat=2)):
            lines.append(f'  law {name}row{k} : {name}(Both({x}, {y})) = {BIT[tab[k]]};')
    return '\n'.join(lines+['}',''])


def read_tables(folder,tables):
    files = [folder/f for f in ('Spec.yuta','Impl.yuta','Proof.yuta')]
    out = {}
    for tab,name in tables.items():
        actual = tuple(BIT.index(check_output([BIN/'yuta-old','verify',*files,name,f'Both({x}, {y})'],
                      text=True).strip()) for x,y in product(BIT,repeat=2))
        assert tab==actual
        out[name] = actual
    return out


def proof(tables,expr):
    def term(t):
        if isinstance(t,str):
            return t
        return f'({t[0]} {term(t[1])} {term(t[2])})'
    s = 'import Std\n\n-- Generated from verified local tables in Examples/B32/Plan.\nnamespace PlannedCircuit\n'
    for name,tab in tables.items():
        s+=f'\ndef {name} : Bool → Bool → Bool\n'
        for z,(x,y) in zip(tab,product(['false','true'],repeat=2)):
            s+=f'  | {x}, {y} => {str(bool(z)).lower()}\n'
    s+=f'''
def circuit (a b c d e f : Bool) := {term(expr)}

theorem realizes : ∀ a b c d e f : Bool,
    circuit a b c d e f = true ↔ (a,b,c) = (d,e,f) := by decide

end PlannedCircuit
'''
    return s


def check(wire=False):
    p = Problem(6,list(map(equal,range(64))))
    opts = p.optimize()
    tables,expr = lower(p,opts[min(opts)])
    with TemporaryDirectory() as d:
        tmp = Path(d)
        (tmp/'Spec.yuta').write_text(spec(tables))
        run([BIN/'yuta-gen',tmp/'Spec.yuta',tmp/'out'],check=True)
        for name in ['Impl.yuta','Proof.yuta']:
            (tmp/'out'/name).rename(tmp/name)
        actual = read_tables(tmp,tables)
        good = proof(actual,expr)
        if wire:
            DEST.mkdir(exist_ok=True)
            for f in tmp.glob('*.yuta'):
                (DEST/f.name).write_bytes(f.read_bytes())
            LEAN.write_text(good)
        for f in tmp.glob('*.yuta'):
            assert f.read_bytes()==(DEST/f.name).read_bytes()
        assert LEAN.read_text()==good
        # A linear, well-typed permutation of the wires. All providers stay valid.
        def cross(t):
            if isinstance(t,str):
                return {'e':'d','d':'e'}.get(t,t)
            return t[0],cross(t[1]),cross(t[2])
        for text,expected in [(good,True),(proof(actual,cross(expr)),False)]:
            r = run(['lake','env','lean','--stdin'],input=text,text=True,capture_output=True,cwd=ROOT)
            assert (r.returncode==0)==expected,r.stdout
            if not expected:
                assert 'decide' in r.stdout and 'false' in r.stdout,r.stdout
        print('distinct tables',len(actual),'miswiring rejected')


if __name__=='__main__':
    check(sys.argv[1:]==['--emit'])
