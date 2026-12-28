"""Ordered histories, hidden events, independent interval propagation and lending."""
from itertools import product
from collections import Counter


def words(n, limit):
    alphabet = list(product(range(n), [0, 1]))
    return [w for k in range(limit+1) for w in product(alphabet, repeat=k)]


def plug(w, s):
    return tuple((j,b*c) for i,b in w for j,c in s[i])


def visible(w):
    return tuple(i for i,b in w if b)


def counts(w, n):
    return tuple(min(2,sum(i == j and (not c or b) for j,b in w))
                 for i in range(n) for c in range(2))


def act(matrix, d):
    return tuple(min(2,sum(col[k]*d[2*j+k%2] for j,col in enumerate(matrix)))
                 for k in range(len(matrix[0])))


def exact():
    cases = 0
    for s in product(words(2,2),repeat=2):
        matrix = [counts(v,2) for v in s]
        for w in words(2,3):
            result = plug(w,s)
            assert counts(result,2) == act(matrix,counts(w,2))
            assert visible(result) == tuple(i for j in visible(w) for i in visible(s[j]))
            cases += 1
    print('fixed',cases)


def intervals():
    # All nonempty subsets of the empty word and four singleton events.
    base = words(2,1)
    stats = Counter()
    for bits in range(1,1<<len(base)):
        ws = [w for i,w in enumerate(base) if bits>>i&1]
        ds = [counts(w,2) for w in ws]
        for s in product(words(1,2),repeat=2):
            matrix = [counts(v,1) for v in s]
            actual = [counts(plug(w,s),1) for w in ws]
            bounds = []
            for op in [min,max]:
                pred = act(matrix,list(map(op,zip(*ds))))
                truth = tuple(map(op,zip(*actual)))
                assert all(op(a,b)==a for a,b in zip(pred,truth))
                bounds.append((pred,truth))
            stats['exact' if all(a==b for a,b in bounds) else 'loose'] += 1
            for c in range(2):
                if bounds[1][0][c]<=1:
                    assert all(a[c]==b[c] for a,b in bounds)
            for target in [(1,1),(1,0)]:
                proof = all(a==target for a,b in bounds)
                correct = all(v==target for v in actual)
                assert not proof or correct
                stats['safe_lost'] += correct and not proof
    print('interval',dict(stats))


def protocol():
    # All words through length 5 on borrow, return and write for two generations.
    actions = list(product(range(3),range(2)))
    classes = {}
    for n in range(6):
        for w in product(range(6),repeat=n):
            g,loan = 0,False
            ok = True
            for idx in w:
                op,expected = actions[idx]
                if expected!=g or (op==1)!=loan:
                    ok = False
                    break
                if op==0:
                    loan = True
                elif op==1:
                    g,loan = g+1,False
            profile = tuple(w.count(i) for i in range(6))
            classes.setdefault(profile,set()).add(ok and not loan)
    print('protocol',len(classes),'classes with both verdicts',sum(len(v)>1 for v in classes.values()))
    assert any(len(v)>1 for v in classes.values())


if __name__ == '__main__':
    exact()
    intervals()
    protocol()


def state_models():
    # Single resource, live and ghost actions as partial functions over two
    # states. Include absorbing failure. Compare the algebraic criterion to
    # reachability over ALL word lengths, using both initial states.
    maps = [(*p,2) for p in product(range(3),repeat=2)]
    ident = (0,1,2)

    def seq(f,g):
        return tuple(g[i] for i in f)

    cnt = Counter()
    for ghost,live in product(maps,repeat=2):
        g2,l2,gl = seq(ghost,ghost),seq(live,live),seq(ghost,live)
        commutes = gl==seq(live,ghost)
        each = seq(g2,ghost)==g2 and seq(l2,live)==l2
        mix = seq(l2,ghost)==l2 and seq(gl,ghost)==gl
        stack = [(0,0,ident)]
        seen = set()
        while stack:
            l,r,f = stack.pop()
            if (l,r,f) in seen:
                continue
            seen.add((l,r,f))
            for b,a in enumerate([ghost,live]):
                stack.append((min(2,l+1),min(2,r+b),seq(f,a)))
        factors = len({(l,r) for l,r,f in seen})==len(seen)
        assert factors == (commutes and each and mix)
        cnt['commute'] += commutes
        cnt['also_saturate'] += commutes and each
        cnt['factor'] += factors
    print('two-state worlds',dict(cnt))


if __name__ == '__main__':
    state_models()
