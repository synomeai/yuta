"""Derive a transition component from hole observations, in either direction."""
from itertools import product
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory
import sys

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT/'.lake/build/bin'
WORDS = [w for k in range(3) for w in product(range(2),repeat=k)]


def component(left):
    # Length 2 suffices for every residual of this particular specification.
    def key(p):
        return tuple((p+t if left else t+p)[1:2] for t in WORDS)
    views = list(dict.fromkeys(map(key,WORDS)))
    assert len(views)==(4 if left else 7)
    states = ['Q'+str(i) for i in range(len(views))]
    src = ['Spec '+('Forward' if left else 'Summary')+' {',
           '  inductive Bit { Low; High; }',
           '  inductive State { '+'; '.join(states)+'; }',
           '  inductive Input { Add(Bit, State); }',
           '  inductive Answer { Empty; LowOut; HighOut; }',
           '  fn reuse step(linear p: Input): State;',
           '  fn reuse finish(linear s: State): Answer;']
    entries = {}
    for i,v in enumerate(views):
        for b,bit in enumerate(['Low','High']):
            after = {key(w+(b,) if left else (b,)+w) for w in WORDS if key(w)==v}
            assert len(after)==1
            result = states[views.index(after.pop())]
            arg = f'Add({bit}, Q{i})'
            src.append(f'  law row{i}{b} : step({arg}) = {result};')
            entries['step',arg] = result
    for i,v in enumerate(views):
        result = {():'Empty',(0,):'LowOut',(1,):'HighOut'}[v[0]]
        src.append(f'  law out{i} : finish(Q{i}) = {result};')
        entries['finish',states[i]] = result
    return '\n'.join(src+['}','']),entries


def verify(left):
    d = ROOT/'Examples/B32'/('Forward' if left else 'Inferred')
    src,expected = component(left)
    assert src==(d/'Spec.yuta').read_text()
    with TemporaryDirectory() as td:
        tmp = Path(td)/'generated'
        run([BIN/'yuta-gen',d/'Spec.yuta',tmp],check=True)
        for f in ['Impl.yuta','Proof.yuta']:
            assert (tmp/f).read_bytes()==(d/f).read_bytes()
        cmd = [BIN/'yuta-old','verify',d/'Spec.yuta',tmp/'Impl.yuta',tmp/'Proof.yuta']
        actual = {k:check_output([*cmd,*k],text=True).strip() for k in expected}
        assert actual==expected
    return actual


if __name__=='__main__':
    if sys.argv[1:]==['--emit']:
        print(component(True)[0],end='')
    else:
        tables = {left:verify(left) for left in (True,False)}
        count = 0
        for n in range(11):
            for w in product(('Low','High'),repeat=n):
                count += 1
                for left,table in tables.items():
                    s = 'Q0'
                    for x in (w if left else reversed(w)):
                        s = table['step',f'Add({x}, {s})']
                    assert table['finish',s]==(w[1]+'Out' if n>1 else 'Empty')
        print('Verified table entries:',sum(map(len,tables.values())), 'paired words:',count)
