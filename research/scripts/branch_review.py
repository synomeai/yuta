"""Static resource experiments for B2.0. Run with python3, no packages."""
from itertools import product
from collections import Counter
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

Q = range(3)  # 2 represents many
D = [(l, r) for l in Q for r in Q if l >= r]
ZERO, LIVE, ERASED = (0, 0), (1, 1), (1, 0)
MODES = dict(index=(ZERO, ZERO), linear=(LIVE, LIVE), erase=(ERASED, ERASED),
             reuse=(ZERO, (2, 2)), ghost=(ZERO, (2, 0)))


def le(x, y):
    return all(a <= b for a, b in zip(x, y))


def component(f, x, y):
    return tuple(f(a, b) for a, b in zip(x, y))


def merge(a, b):
    return component(min, a[0], b[0]), component(max, a[1], b[1])


def combine(f, a, b):
    return tuple(component(lambda x, y: min(2, f(x, y)), x, y) for x, y in zip(a, b))


def seq(a, b):
    return combine(int.__add__, a, b)


def mul(a, b):
    return combine(int.__mul__, a, b)


def fits(z, mode):
    l, h = MODES[mode]
    return le(l, z[0]) and le(z[1], h)


def partition(observe):
    # Refine by each binary operation with every possible constant.
    # All three are commutative. Repeating to stability handles nested contexts.
    bands = [(l, h) for l, h in product(D, repeat=2) if le(l, h)]
    def classify(obs):
        ids = {}
        return {b: ids.setdefault(obs(b), len(ids)) for b in bands}
    ids = classify(observe)
    while True:
        new = classify(lambda b: (ids[b], tuple(ids[op(b, k)] for k in bands
                                                for op in (merge, seq, mul))))
        if new == ids:
            return ids
        ids = new


def domain():
    def obs(b):
        return tuple(fits(b, m) for m in MODES) + (b[1][0] > 0, b[1][1] > 0)
    def upper(b):
        return obs(b) + tuple(le(b[1], h) for _, h in MODES.values())
    def keep_hi(b):
        return upper(b) + (b[1],)
    def exact(b):
        return upper(b) + (b if b[0] == b[1] else None,)
    for name, observe, expected in [
        ('budget+support', obs, 6), ('+upper', upper, 8), ('+exact H', keep_hi, 9),
        ('+recognize singleton and recover D', exact, 17), ('endpoints', lambda b: b, 20)
    ]:
        ids = partition(observe)
        assert len(set(ids.values())) == expected and len(ids) == 20
        print(name, len(set(ids.values())), 'classes over', len(ids))
        if observe == keep_hi:
            def compact(b):
                return (ZERO if b[1][0] == 2 else b[0], b[1])
            for x, y in product(ids, repeat=2):
                assert (ids[x] == ids[y]) == (compact(x) == compact(y))
                for op in (merge, seq, mul):
                    assert compact(op(x, y)) == compact(op(compact(x), compact(y)))
        if observe == upper:
            for i in sorted(set(ids.values())):
                print(' ', i, ' '.join('%d%d-%d%d' % (a+b)
                                        for (a, b), j in ids.items() if j == i))
    # Both runtime choices are possible under exactly one logical use.
    mixed = merge((LIVE, LIVE), (ERASED, ERASED))
    assert mixed == (ERASED, LIVE)
    assert not fits(mixed, 'linear') and not fits(mixed, 'erase')
    erase = (ERASED, ERASED)
    assert fits(mul(mixed, erase), 'erase')
    # Same upper and same "non-singleton" flag, but after erasure
    # only one of the two intervals meets the exactly-once obligation.
    other = (ZERO, LIVE)
    assert not fits(mul(other, erase), 'erase')


def hull(values):
    values = iter(values)
    v = next(values)
    b = (v, v)
    for x in values:
        b = merge(b, (x, x))
    return b


def exhaustive():
    # Two occurrences of a binary guard. Each branch has one D cost,
    # including ghost and repeated costs. Count per slot, per mode.
    for shared in (False, True):
        counts = Counter()
        for a, b, c, d in product(D, repeat=4):
            z = seq(hull([a, b]), hull([c, d]))
            pairs = [(a, c), (b, d)] if shared else product((a, b), (c, d))
            runs = [component(lambda i, j: min(2, i+j), x, y) for x, y in pairs]
            if not shared:
                assert z == hull(runs)
            for mode in MODES:
                exact = all(fits((x, x), mode) for x in runs)
                tests = {'interval': fits(z, mode),
                         'max': fits((z[1], z[1]), mode),
                         'same': a == b and c == d and fits(z, mode),
                         'guard': fits(hull(runs), mode)}
                counts['legal'] += exact
                for label, res in tests.items():
                    counts[label, 'fp'] += res and not exact
                    counts[label, 'fn'] += not res and exact
        assert not counts['interval','fp']
        assert counts['interval','fn'] == (4 if shared else 0)
        assert counts['max','fp'] == 12
        assert not counts['guard','fp'] and not counts['guard','fn']
        if not shared:
            assert not counts['interval','fn']
        print('same guard' if shared else 'independent', len(D)**4*len(MODES),
              'legal', counts['legal'], 'errors (unsafe accept, false reject)',
              {key: (counts[key,'fp'], counts[key,'fn']) for key in tests})


def predicates():
    # Two pure predicates over two stable bits, all truth tables.
    # First step uses the slot iff f, second iff not g.
    # Compare splitting on a single tracked bit with exact assignments.
    rows = list(product((False, True), repeat=2))
    tables = list(product((False, True), repeat=len(rows)))
    for mode, value in [('linear', LIVE), ('erase', ERASED)]:
        counts = Counter()
        for f, g in product(tables, repeat=2):
            def analyze(groups):
                for group in groups:
                    a = hull(value if f[i] else ZERO for i in group)
                    b = hull(ZERO if g[i] else value for i in group)
                    if not fits(seq(a, b), mode):
                        return False
                return True
            for label, groups in [('forget', [range(4)]),
                                  ('one bit', [[0,1],[2,3]]),
                                  ('either one bit', [[0,2],[1,3]]),
                                  ('both', [[i] for i in range(4)])]:
                ok = analyze(groups)
                assert not ok or f == g
                if label == 'both':
                    assert ok == (f == g)
                if label == 'either one bit':
                    ok |= analyze([[0,1],[2,3]])
                counts[label] += ok
        print('predicate pairs', mode, len(tables)**2, 'accepted', dict(counts))


def scenarios():
    # Slots here represent static resource obligations, not real file IO.
    for name, mode, first, second, same in [
        ('commit / rollback', 'linear', (LIVE,ZERO), (ZERO,LIVE), True),
        ('discharge proof', 'erase', (ERASED,ZERO), (ZERO,ERASED), True),
        ('new response, same field name', 'linear', (LIVE,ZERO), (ZERO,LIVE), False),
        ('duplicated commit', 'linear', (LIVE,ZERO), (LIVE,ZERO), True),
        ('mixed live and erased', 'linear', (LIVE,ZERO), (ZERO,ERASED), True),
        ('shared logger', 'reuse', (LIVE,ZERO), (ZERO,LIVE), True),
        ('single case', 'linear', (LIVE,LIVE), (ZERO,ZERO), False)]:
        def accepts(paths):
            return fits(hull(component(lambda a,b: min(2,a+b), first[i], second[j])
                             for i,j in paths), mode)
        same_only = accepts([(0,0),(1,1)])
        actual = same_only if same else accepts(product(range(2),repeat=2))
        abstract = fits(seq(hull(first),hull(second)),mode)
        assert not abstract or actual
        print(name, 'interval / feasible / assume same', abstract, actual, same_only)
        if name.startswith('new response'):
            assert same_only and not actual


def bdd_counts(n, grouped):
    # Resource j is used if a_j, and again if not b_j. All exact iff a=b.
    # Count reduced ordered binary decision diagram nodes for that conjunction.
    # State is the outstanding bits, not a full assignment.
    nodes, memo = {}, {}
    def visit(step, pending):
        if step == 2*n:
            return 1
        key = (step, pending)
        if key in memo:
            return memo[key]
        if (step < n if grouped else step % 2 == 0):
            lo, hi = (visit(step+1, pending+(x,)) for x in (0,1))
        else:
            child = visit(step+1,pending[1:])
            lo, hi = (0,child) if pending[0] else (child,0)
        out = lo if lo == hi else nodes.setdefault((step,lo,hi),len(nodes)+2)
        memo[key] = out
        return out
    visit(0, ())
    return len(nodes)


def size():
    for n in (1, 4, 8, 12, 16):
        a,b = bdd_counts(n,False), bdd_counts(n,True)
        assert a == 3*n and b == 3*(2**n-1)
        print('slots / assignments / distinct cost vectors / paired BDD / grouped BDD',
              n, 4**n, 3**n, a, b)


def actual_cli():
    root = Path(__file__).resolve().parents[2]
    src = root / 'research/BranchRoute.yuta'
    cli = root / '.lake/build/bin/yuta-old'
    with TemporaryDirectory() as tmp:
        project = Path(tmp) / 'run.yutap'
        (Path(tmp) / src.name).write_bytes(src.read_bytes())
        for impl, tag in product(('Capture', 'PassOnce'), ('Keep', 'Flip')):
            project.write_text(f'source {src.name}\ntarget Route Impl.{impl}\n'
                               f'entry route byte {tag} input\n')
            result = run([cli, 'run', project, '11', '23'], text=True, capture_output=True)
            if impl == 'Capture':
                assert result.returncode == 1 and 'Fault.capture' in result.stderr, result
            else:
                assert result.returncode == 0, result
                assert result.stdout.strip() == ('(11, 23)' if tag == 'Keep' else '(23, 11)')
    print('B1: rejected reusable captures and ran both linear routes')


if __name__ == '__main__':
    domain()
    exhaustive()
    predicates()
    scenarios()
    size()
    actual_cli()
