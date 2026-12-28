"""Z3: reachable-state refinement and independent shortest distinguishing experiments."""
import json
from collections import deque
from itertools import combinations


def classes(keys):
    ids = {}
    return tuple(ids.setdefault(x, len(ids)) for x in keys)


def witness(i, j, edges, obs, alphabet):
    # Exhaust the product graph, not a preselected horizon.
    q, done = deque([(i, j, ())]), {(i, j)}
    while q:
        i, j, path = q.popleft()
        if obs[i] != obs[j]:
            return path
        for name, x, y in zip(alphabet, edges[i], edges[j]):
            if (x, y) not in done:
                done.add((x, y))
                q.append((x, y, path + (name,)))
    return None


def analyze(initial, alphabet, step, observe, example):
    states, paths, edges = [initial], [()], []
    for i, s in enumerate(states):
        row = []
        for a in alphabet:
            t = step(s, a)
            if t not in states:
                states.append(t)
                paths.append(paths[i]+(a,))
            row.append(states.index(t))
        edges.append(row)
    obs = list(map(observe, states))
    part = classes(obs)
    now = len(set(part))
    sizes = [now]
    while True:
        nxt = classes((obs[i], tuple(part[j] for j in row)) for i, row in enumerate(edges))
        if part == nxt:
            break
        part = nxt
        sizes.append(len(set(part)))
    n = len(states)
    pairs = {}
    for i, j in combinations(range(n), 2):
        path = witness(i, j, edges, obs, alphabet)
        assert (path is None) == (part[i] == part[j])
        pairs[i, j] = path
    reps = [part.index(c) for c in range(sizes[-1])]
    table = [[part[j] for j in edges[i]] for i in reps]
    actions = classes(zip(*table))
    for i in range(n):
        assert obs[i] == obs[reps[part[i]]]
        for a in range(len(alphabet)):
            assert table[part[i]][actions.index(actions[a])] == part[edges[i][a]]
    def follow(h):
        i = 0
        for a in h:
            i = edges[i][alphabet.index(a)]
        return i
    h, k = example
    i, j = follow(h), follow(k)
    assert obs[i] == obs[j]
    word = witness(i, j, edges, obs, alphabet)
    if word is not None:
        assert obs[follow(h+word)] != obs[follow(k+word)]
    return dict(reachable=n, current=now, future=sizes[-1], refinement=sizes,
                pair_checks=len(pairs), longest_shortest=max((len(p) for p in pairs.values()
                                                              if p is not None), default=0),
                operations={a: actions[i] for i, a in enumerate(alphabet)},
                histories=example, current_answer=obs[i], shortest=word,
                answers=None if word is None else (obs[follow(h+word)], obs[follow(k+word)]),
                representative_histories=[paths[i] for i in reps],
                outputs=[obs[i] for i in reps], transitions=table)


def cell(s, a):
    v, _ = s
    if a == 'get':
        return v, v
    return int(a[-1]), None


def handle(s, a):
    generation, _ = s
    if a == 'new':
        return (generation+1) % 4, None
    return generation, int(a[-1]) == generation


def timer(s, a):
    return 0 if a == 'start' else min(s+1, 5)


def codec(s, a):
    byte, version, _ = s
    if a == 'read':
        return byte, version, byte ^ version
    return int(a[-1]), int(a[0]), None


def driver(s, a):
    pending, gen, _ = s
    if a == 'drain':
        return False, gen, 'ok'
    if a == 'switch':
        return pending, int(not pending), 'reject' if pending else 'ok'
    return pending, gen, 'ok'


def experiments():
    last = lambda s: s[-1]
    return {
        'E2': ((0, None), ['set0','set1','clear0','get'], cell, last,
               (('set0',), ('set1',))),
        'E5': ((0, None), ['new','test0','test1','test2','test3'], handle, last,
               ((), ('new',))),
        'E8': (0, ['start','tick'], timer, lambda s: s == 5, ((), ('tick',))),
        'E9': ((0,0,None), ['0:0','0:1','1:0','1:1','read'], codec, last,
               (('0:0',), ('1:0',))),
        'E10': ((True,0,'ok'), ['drain','switch','idle'], driver, last,
                ((), ('drain',))),
        'E10-hidden': ((True,0,'ok'), ['drain','switch','idle'], driver, lambda _: None,
                       ((), ('drain',))),
    }


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions')
    results = {k: analyze(*args) for k, args in experiments().items()}
    assert results['E2']['operations']['set0'] == results['E2']['operations']['clear0']
    assert results['E8']['shortest'] == ('tick',)*4
    assert results['E10-hidden']['shortest'] is None
    print(json.dumps(results, ensure_ascii=False, indent=2))
