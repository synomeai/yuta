"""Keep the working fragment and today's expressiveness gaps distinct."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
from subprocess import run

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / '.lake/build/bin/yuta'
F = ROOT / 'Examples/B50'


def cli(*args, reject=None):
    p = run([BIN, *args], capture_output=True, text=True, timeout=20)
    text = (p.stdout + p.stderr).strip()
    if reject is not None:
        assert p.returncode > 0 and reject in text, (args, text)
    else:
        assert p.returncode == 0, (args, text)
    return text


def test(tmp):
    spec, impl, proof, cases, alt, cp, general, src = [
        F / (name + '.yuta') for name in
        ('Spec', 'Impl', 'Proof', 'Cases', 'Split', 'CasesProof', 'SplitProof', 'Join')]
    cli('check', src)
    cli('verify', spec, impl, proof)
    cli('verify', cases, alt, cp)
    cli('verify', spec, alt, general, reject='uncovered branch')
    cli('verify', cases, alt, proof, reject='wrong proof provider')
    # Compare a call to the checked join with its inline equivalent.
    def candidate(s):
        path = tmp / 'candidate.yuta'
        path.write_text(s)
        return path

    code = src.read_text()
    assert impl.read_text() in code
    with_fold = code.replace('fn reuse join', 'fn reuse mirror(linear t: Tree(Bit)): Tree(Bit);\n  fn reuse join')
    with_fold = with_fold.rstrip()[:-1] + '''
      fn mirror(t) {
        fold t { Empty => Empty; Node(l, x, r) => Node(r, x, l); }
      }
    }'''
    inline = candidate(with_fold)
    cli('check', inline)
    called = with_fold.replace('Node(l, x, r) => Node(r, x, l)', 'Node(l, x, r) => join(Give(l, x, r))')
    value = 'Node(Node(Empty, On, Node(Empty, Off, Empty)), Off, Empty)'
    expected = cli('run', inline, 'mirror', value)
    assert expected == 'Node(Empty, Off, Node(Node(Empty, Off, Empty), On, Empty))'
    assert cli('run', candidate(called), 'mirror', value) == expected
    outputs = {}
    for a, b in product('lr', repeat=2):
        result = f'Node({a}, x, {b})'
        cli('check', candidate(code.replace('Node(r, x, l)', result)),
            reject='Fault.budget' if a == b else None)
        if a != b:
            cli('verify', spec, candidate(impl.read_text().replace('Node(r, x, l)', result)),
                proof, reject=None if a == 'r' else 'symbolic result violates law')
            outputs[a, b] = a == 'r'
    assert outputs == {('l','r'):False, ('r','l'):True}
    print('B5.0 placement, linearity, proof identity, exchange and partition checks passed')


if __name__ == '__main__':
    with TemporaryDirectory() as directory:
        test(Path(directory))
