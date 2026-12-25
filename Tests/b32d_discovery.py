"""Independent finite oracle for DiscoverGoal, plus actual fold regressions."""
from collections import Counter
from itertools import product
from pathlib import Path
from subprocess import check_output


def binary():
    # Three allowed results and one failure. Every row is ordered.
    sets = [frozenset([0] + [i for i in (1, 2) if i & mask]) for mask in range(4)]
    pairs = {s: [3*x+y for x in s for y in s] for s in sets}
    counts = Counter()
    for op in product(range(4), repeat=9):
        contracts = [s for s in sets if all(op[i] in s for i in pairs[s])]
        reachable = sets[0]
        while 3 not in reachable:
            more = reachable.union(op[i] for i in pairs[reachable])
            if more == reachable:
                break
            reachable = more
        assert bool(contracts) == (3 not in reachable)
        if not contracts:
            counts["unsafe"] += 1
            continue
        assert reachable == frozenset.intersection(*contracts)
        counts["safe"] += 1
        counts["needs_strengthening"] += sets[-1] not in contracts
        counts["multiple_maximal"] += frozenset.union(*contracts) not in contracts
    assert counts["safe"] + counts["unsafe"] == 4**9
    print("binary", dict(counts))


def unary():
    rounds = Counter()
    for op in product(range(6), repeat=5):
        s = set(range(5))
        n = 0
        while True:
            nxt = {x for x in s if op[x] in s}
            if nxt == s:
                break
            s = nxt
            n += 1
        for x in range(5):
            seen = set()
            y = x
            while y != 5 and y not in seen:
                seen.add(y)
                y = op[y]
            assert (x in s) == (y != 5)
        rounds[n] += 1
    assert sum(rounds.values()) == 6**5
    print("unary rounds", dict(sorted(rounds.items())))


def programs():
    root = Path(__file__).resolve().parents[1]
    folder = root / 'Examples/B32/Recursive'
    for name, args in [('Sequence', []), ('Documents', ['Examples/B26/Mirror.yuta'])]:
        actual = check_output(['lake', 'env', 'lean', '--run', 'research/RecursiveGoal.lean', *args],
                              cwd=root, timeout=60)
        assert actual == (folder / (name + '.yuta')).read_bytes()

    def execute(name, fn, x):
        return check_output([root / '.lake/build/bin/yuta-old', 'run', folder / (name + '.yuta'),
                             fn, x], text=True, timeout=15).strip()

    xs = ['Nil']
    for _ in range(4):
        xs = ['Nil'] + [f'Cons({b}, {t})' for b, t in product(['Off','On'], xs)]
    atoms = ['Blank', 'Text(A)', 'Text(B)', 'Text(C)']
    trees = atoms + [f'Join({l}, {m}, {r})' for l, m, r in product(atoms, 'ABC', atoms)]
    trees += [f'Join({trees[-2]}, C, {trees[6]})',
              'Join(Blank, A, Join(Text(B), C, Join(Blank, B, Text(A))))']
    for name, inputs in [('Sequence', xs), ('Documents', trees)]:
        for x in inputs:
            assert execute(name, 'roundTrip', x) == x
        print(name, len(inputs))
    assert execute('Documents', 'write', 'Join(Text(A), B, Blank)') == 'Join(Blank, B, Text(A))'
    assert execute('Sequence', 'write', 'Cons(On, Cons(Off, Nil))') == 'Push(Push(Empty, Off), On)'


if __name__ == '__main__':
    unary()
    binary()
    programs()
