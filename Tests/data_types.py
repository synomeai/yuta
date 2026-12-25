"""Run after lake build yuta-old. Compare CLI results against independent models."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from itertools import product

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'Examples/Data'
YUTA = ROOT / '.lake/build/bin/yuta-old'


def cli(*args, reject=None):
    p = run([YUTA, *args], text=True, capture_output=True, timeout=15)
    out = (p.stdout + p.stderr).strip()
    if reject is None:
        assert p.returncode == 0, (args, out)
    else:
        print('rejected:', out[:130])
        assert p.returncode > 0 and reject in out, (args, reject, out)
    return p.stdout.strip()


def file(name):
    return DATA / (name + '.yuta')


def nat(n):
    return 'Succ(' * n + 'Zero' + ')' * n


def seq(xs):
    return ''.join('Cons(' + x + ', ' for x in xs) + 'Nil' + ')' * len(xs)


BITS = ('Off', 'On')


def trees(n):
    if n == 0:
        yield None
    for k in range(n):
        yield from product(trees(k), BITS, trees(n - 1 - k))


def tree(t):
    if t is None:
        return 'Empty'
    l, x, r = t
    return f'Node({tree(l)}, {x}, {tree(r)})'


def mirror(t):
    return None if t is None else (mirror(t[2]), t[1], mirror(t[0]))


def rotate(t):
    if t is None or t[0] is None:
        return t
    (a, x, b), y, c = t
    return a, x, (b, y, c)


def examples():
    for n in range(6):
        for fn, result in [('increment', n+1), ('predecessor', max(0, n-1)),
                           ('twice', 2*n), ('oddNumber', 2*n+1)]:
            assert cli('run', file('Nat'), fn, nat(n)) == nat(result)
    for n in range(4):
        for xs in product(BITS, repeat=n):
            swapped = xs[:2][::-1] + xs[2:]
            marked = [v for x in xs for v in ('On', x)]
            spine, bits = None, 'End'
            for x in reversed(xs):
                spine, bits = (None, x, spine), f'Put{x}({bits})'
            for fn, ys in [('swapFirst', swapped), ('mark', marked), ('swapBack', xs)]:
                assert cli('run', file('List'), fn, seq(xs)) == seq(ys)
            assert cli('run', file('Spine'), seq(xs)) == tree(spine)
            assert cli('run', file('BitLength'), bits) == nat(n)
        for t in trees(n):
            for fn, u in [('mirror', mirror(t)), ('rotateRight', rotate(t)), ('mirrorBack', t)]:
                assert cli('run', file('Tree'), fn, tree(t)) == tree(u)


def probes(tmp):
    path = tmp / 'Impl.yuta'

    def bad(src, msg):
        path.write_text(src)
        cli('check', path, reject=msg)

    for name in ['Nat', 'List', 'Tree']:
        spec, impl, proof = [DATA / name / (s + '.yuta') for s in ('Spec','Impl','Proof')]
        assert impl.read_text().split('{', 1)[1].rsplit('}', 1)[0].strip() in file(name).read_text()
        cli('verify', spec, impl, proof)
        if name == 'List':
            def wrong(s):
                return s.replace('Cons(y, Cons(x, rest))', 'Cons(x, Cons(y, rest))')
            path.write_text(wrong(file(name).read_text()))
            cli('check', path)
            path.write_text(wrong(impl.read_text()))
            cli('verify', spec, path, proof, reject='symbolic result violates law')
        if name == 'Nat':
            # Both implementations compute the identity. The fold still needs induction on the unknown predecessor.
            identity = tmp / 'Spec.yuta'
            identity.write_text(spec.read_text().replace('= k;', '= Succ(k);'))
            copy = impl.read_text().replace('=> k;', '=> Succ(k);')
            path.write_text(copy)
            cli('verify', identity, path, proof)
            folded = copy.replace('case n', 'fold n')
            path.write_text(identity.read_text().split('law floor')[0] + '}\n' + folded)
            cli('check', path)
            path.write_text(folded)
            cli('verify', identity, path, proof, reject='unresolved: need constructor or induction')

    linear = 'each linear field must be used once'
    arith = file('Nat').read_text()
    bad("""Spec Plus {
      inductive Nat { Zero; Succ(Nat); }
      fn reuse add(linear n: Nat, linear m: Nat): Nat;
    }
    Impl Unary : Spec.Plus {
      fn add(n, m) { fold n { Zero => m; Succ(k) => Succ(k); } }
    }""", 'expected: )')
    path.write_text(arith.replace('Succ(Succ(doubled))', 'increment(increment(doubled))'))
    assert cli('run', path, 'twice', 'Succ(Zero)') == 'Succ(Succ(Zero))'
    bad(file('Tree').read_text().replace('Node(r, x, l)', 'Node(r, x, r)'), linear)
    count = """Spec Measure {
      inductive Nat { Zero; Succ(Nat); }
      inductive Bit { Off; On; }
      inductive List(A) { Nil; Cons(A, List(A)); }
      fn reuse length(linear xs: List(Bit)): Nat;
    }
    Impl Counter : Spec.Measure {
      fn length(xs) { fold xs { Nil => Zero; Cons(x, n) => Succ(n); } }
    }"""
    bad(count, linear)
    bad(count.replace('Cons(x, n) => Succ(n);', 'Cons(Off, n) => Succ(n); Cons(On, n) => Succ(n);'), 'duplicate branch')
    bad("""Spec Size {
      inductive Nat { Zero; Succ(Nat); }
      inductive Shape { Empty; Branch(Shape, Shape); }
      fn reuse size(linear t: Shape): Nat;
    }
    Impl Count : Spec.Size {
      fn size(t) { fold t { Empty => Zero; Branch(l, r) => Succ(add(l, r)); } }
    }""", 'unknown constructor or field add')
    bad(file('List').read_text().replace('List(Bit)', 'List(A)'), 'unknown type A')


if __name__ == '__main__':
    for example in DATA.glob('*.yuta'):
        cli('check', example)
    with TemporaryDirectory() as d:
        probes(Path(d))
    examples()
    print('Data examples passed')
