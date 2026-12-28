"""UK-H16 の反例探し。小さい機械と関係を全部調べる。

    python3 research/scripts/finite/observation_finite.py        # 全部
    python3 research/scripts/finite/observation_finite.py choice # 一つだけ

機械の一歩は、状態と操作から「起こり得る (出力, 次の状態)」の空でない集合を返す。
None は応答が無いこと。包含と模倣は有限の状態で厳密に決めるので、深さの打ち切りは無い。
"""
import itertools as it
import random
import sys
from functools import lru_cache

OUT = (0, 1)


def subsets(xs, least=0):
    xs = list(xs)
    return [frozenset(c) for n in range(least, len(xs) + 1) for c in it.combinations(xs, n)]


# --- 機械 ---------------------------------------------------------------

def deterministic(states, acts, outs=OUT):
    cells = list(it.product(outs, range(states)))
    for row in it.product(cells, repeat=states * acts):
        yield tuple(tuple(frozenset([row[s * acts + a]]) for a in range(acts)) for s in range(states))


def choosing(states, acts, outs=OUT):
    cells = subsets(it.product(outs, range(states)), 1)
    for row in it.product(cells, repeat=states * acts):
        yield tuple(tuple(row[s * acts + a] for a in range(acts)) for s in range(states))


def included(f, x, g, y, acts=None):
    """f を x から動かした履歴が、すべて g を y から動かした履歴でもある。"""
    acts = range(len(f[0])) if acts is None else acts
    seen, todo = set(), [(x, frozenset([y]))]
    while todo:
        p = todo.pop()
        if p in seen:
            continue
        seen.add(p)
        s, know = p
        for a in acts:
            for o, t in f[s][a]:
                after = frozenset(v for u in know for q, v in g[u][a] if q == o)
                if not after:
                    return False
                todo.append((t, after))
    return True


def largest(f, g, acts=None, both=False):
    """最大の前方シミュレーション。both なら双模倣。"""
    acts = range(len(f[0])) if acts is None else acts
    r = set(it.product(range(len(f)), range(len(g))))
    while True:
        keep = {(x, y) for x, y in r if all(
            all(any(o == q and (t, v) in r for q, v in g[y][a]) for o, t in f[x][a]) and
            (not both or all(any(o == q and (t, v) in r for o, t in f[x][a]) for q, v in g[y][a]))
            for a in acts)}
        if keep == r:
            return r
        r = keep


def is_sim(f, g, r, acts=None):
    acts = range(len(f[0])) if acts is None else acts
    return all(any(o == q and (t, v) in r for q, v in g[y][a])
               for x, y in r for a in acts for o, t in f[x][a])


def join(r, s):
    return {(x, z) for x, y in r for w, z in s if y == w}


def reach(f, x, acts=None):
    acts = range(len(f[0])) if acts is None else acts
    seen, todo = {x}, [x]
    while todo:
        s = todo.pop()
        for a in acts:
            for _, t in f[s][a]:
                if t not in seen:
                    seen.add(t)
                    todo.append(t)
    return seen


def show(f):
    return ' | '.join(f'{s}:' + ' '.join(
        '{' + ','.join(f'{o}→{t}' for o, t in sorted(c)) + '}' for c in row) for s, row in enumerate(f))


class Tally:
    def __init__(self, claim):
        self.claim, self.tried, self.bad, self.first = claim, 0, 0, None

    def add(self, ok, witness=None):
        self.tried += 1
        if not ok:
            self.bad += 1
            if self.first is None:
                self.first = witness() if callable(witness) else witness

    def report(self, expect):
        got = 'holds' if self.bad == 0 else 'fails'
        flag = '' if got == expect else '   *** 予想と違う'
        print(f'  [{got}] {self.claim}: {self.tried} 件中 反例 {self.bad}{flag}')
        if self.first is not None:
            print(f'          例 {self.first}')
        assert self.tried > 0 and not flag, self.claim


# --- 1 決定的で全域 -----------------------------------------------------

def total():
    print('1. 決定的で全域な機械')
    ms = list(deterministic(2, 2))
    a = Tally('履歴の一致 = 前方シミュレーションの存在 = 双模倣の存在')
    for f, g in it.product(ms, ms):
        r, b = largest(f, g), largest(f, g, both=True)
        same = included(f, 0, g, 0)
        a.add(same == ((0, 0) in r) == ((0, 0) in b), lambda: (show(f), show(g)))
    a.report('holds')
    small = list(deterministic(2, 1))
    rels = subsets(it.product(range(2), range(2)))
    b = Tally('R と S がシミュレーションなら R;S もそう')
    c = Tally('対照: 出力の一致を落とした R でも履歴が一致する')
    for f, g in it.product(small, small):
        for r in rels:
            if (0, 0) in r and all((next(iter(f[x][0]))[1], next(iter(g[y][0]))[1]) in r for x, y in r):
                c.add(included(f, 0, g, 0), lambda: (show(f), show(g), sorted(r)))
    for f, g, h in it.product(small, repeat=3):
        rs = [r for r in rels if is_sim(f, g, r)]
        ss = [s for s in rels if is_sim(g, h, s)]
        for r, s in it.product(rs, ss):
            b.add(is_sim(f, h, join(r, s)))
    b.report('holds')
    c.report('fails')


# --- 2 非決定的 ---------------------------------------------------------

def outcomes(f, x, test):
    """利用側 test が見得る結果の集合。

    ('done',)、('ask', a, 出力ごとの続き)、('copy', t, u)。copy は状態を複製する。"""
    if test[0] == 'done':
        return {()}
    if test[0] == 'copy':
        return set(it.product(outcomes(f, x, test[1]), outcomes(f, x, test[2])))
    return {(o, r) for o, t in f[x][test[1]] for r in outcomes(f, t, test[2][o])}


def clients(depth, acts, copy):
    if depth == 0:
        return [('done',)]
    below = clients(depth - 1, acts, copy)
    asks = [('ask', a, k) for a in range(acts) for k in it.product(below, repeat=2)]
    return [('done',)] + asks + ([('copy', t, u) for t, u in it.combinations(asks, 2)] if copy else [])


def distinguisher(f, g):
    """f の状態0が g の状態0で模倣できないとき、両者を見分ける利用側を作る。

    x の一歩 (o, t) に g のどの後続 v も追いつけないなら、t と各 v を見分ける利用側を
    状態の複製の上で全部試す。模倣が破れる段数についての帰納法なので必ず終わる。"""
    layers = [set(it.product(range(len(f)), range(len(g))))]
    while True:
        r = layers[-1]
        keep = {(x, y) for x, y in r if all(any(o == q and (t, v) in r for q, v in g[y][a])
                                            for a in range(len(f[0])) for o, t in f[x][a])}
        if keep == r:
            break
        layers.append(keep)

    def build(x, y):
        k = next(i for i, r in enumerate(layers) if (x, y) not in r)
        for a in range(len(f[0])):
            for o, t in f[x][a]:
                rivals = [v for q, v in g[y][a] if q == o]
                if all((t, v) not in layers[k - 1] for v in rivals):
                    after = ('done',)
                    for v in rivals:
                        after = ('copy', build(t, v), after)
                    return ('ask', a, tuple(after if q == o else ('done',) for q in OUT))
    return build(0, 0)


def choice():
    print('2. 非決定的な機械(応答は必ずある)')
    ms = list(choosing(2, 1))
    a = Tally('履歴の包含 → 前方シミュレーションの存在')
    b = Tally('前方シミュレーションの存在 → 履歴の包含')
    c = Tally('両方向の前方シミュレーション → 双模倣')
    split = []
    for f, g in it.product(ms, ms):
        r, inc = (0, 0) in largest(f, g), included(f, 0, g, 0)
        if inc and not r:
            split.append((f, g))
        if inc:
            a.add(r, lambda: (show(f), show(g)))
        if r:
            b.add(inc)
            if (0, 0) in largest(g, f):
                c.add((0, 0) in largest(f, g, both=True), lambda: (show(f), show(g)))
    a.report('fails')
    b.report('holds')
    c.report('fails')

    rng = random.Random(14)
    d = Tally('線形な利用側(深さ3まで全部)の結果の包含 ← 履歴の包含')
    two = [tuple(tuple(rng.choice(subsets(it.product(OUT, range(2)), 1)) for _ in range(2))
                 for _ in range(2)) for _ in range(1500)]
    linear = clients(2, 2, False)
    pairs = [(f, g) for f, g in zip(two, two[1:] + two[:1])]
    pairs += [(f, tuple(tuple(c | d for c, d in zip(p, q)) for p, q in zip(f, g))) for f, g in pairs]
    e = Tally('線形な利用側で区別できない → 履歴の包含(深さ4の利用側、2状態)')
    f4 = [t for t in clients(4, 1, False)]
    for f, g in pairs:
        if included(f, 0, g, 0):
            d.add(all(outcomes(f, 0, t) <= outcomes(g, 0, t) for t in linear))
    for f, g in rng.sample(list(it.product(ms, ms)), 1500):
        if not included(f, 0, g, 0):
            deep = ('done',)
            for _ in range(5):
                deep = ('ask', 0, (deep, deep))
            e.add(not outcomes(f, 0, deep) <= outcomes(g, 0, deep), lambda: (show(f), show(g)))
    d.report('holds')
    e.report('holds')

    h = Tally('状態を複製できる利用側でも、履歴の包含だけで結果が包含される')
    i = Tally('状態を複製できる利用側の結果の包含 ← 前方シミュレーション')
    def probe(n):
        t = ('done',)
        for _ in range(n):
            t = ('ask', 0, (t, t))
            t = ('copy', t, t)
        return t
    ts = [probe(1), probe(2), ('ask', 0, (probe(2), probe(2)))]
    for f, g in rng.sample(split, min(400, len(split))):
        h.add(all(outcomes(f, 0, t) <= outcomes(g, 0, t) for t in ts), lambda: (show(f), show(g)))
    simd = [(f, g) for f, g in rng.sample(list(it.product(ms, ms)), 6000) if (0, 0) in largest(f, g)]
    for f, g in simd[:400]:
        i.add(all(outcomes(f, 0, t) <= outcomes(g, 0, t) for t in ts))
    h.report('fails')
    i.report('holds')
    j = Tally('前方シミュレーションが無ければ、それを見分ける「複製する利用側」を組み立てられる')
    for f, g in split:
        t = distinguisher(f, g)
        j.add(not outcomes(f, 0, t) <= outcomes(g, 0, t), lambda: (show(f), show(g)))
    j.report('holds')


# --- 3 仕様を挟んだ交換 -------------------------------------------------

def spec():
    print('3. 同じ仕様を満たす二つの部品')
    impl = list(deterministic(2, 1))
    a = Tally('仕様の応答が一意なら、両方が仕様を満たす部品の履歴は一致する')
    b = Tally('対照: 仕様の応答が一意でなくても一致する')
    c = Tally('到達する範囲でだけ応答が一意なら一致する')
    def unique(p, states):
        return all(len(p[s][0]) == 1 for s in states)
    for p in choosing(2, 1):
        ok = [f for f in impl if (0, 0) in largest(f, p)]
        for f, g in it.product(ok, ok):
            same = included(f, 0, g, 0)
            w = lambda: ('仕様 ' + show(p), show(f), show(g))
            if unique(p, range(2)):
                a.add(same)
            else:
                b.add(same, w)
            if unique(p, reach(p, 0)):
                c.add(same)
    a.report('holds')
    b.report('fails')
    c.report('holds')


# --- 4 移行 -------------------------------------------------------------

def spliced(f, m, g):
    """f を動かし、途中の好きな時点で一度だけ m で移して g を続ける機械。"""
    n = len(f)
    shift = lambda c: frozenset((o, t + n) for o, t in c)
    return tuple(tuple(f[s][a] | shift(g[m[s]][a]) for a in range(len(f[0]))) for s in range(n)) + \
        tuple(tuple(shift(c) for c in row) for row in g)


def migrate():
    print('4. 状態の移行 m : S_old → S_new')
    det = list(deterministic(2, 1))
    maps = list(it.product(range(2), repeat=2))
    a = Tally('決定的: 途中で移行しても履歴が変わらない = 到達する全状態で m(s) と s の履歴が一致')
    z = Tally('対照: 決定的: 初期状態だけ対応していれば、途中で移行してよい')
    for f, g, m in it.product(det, det, maps):
        whole = included(spliced(f, m, g), 0, f, 0)
        a.add(whole == all(included(g, m[s], f, s) for s in reach(f, 0)))
        if included(g, m[0], f, 0):
            z.add(whole, lambda: (show(f), m, show(g)))
    a.report('holds')
    z.report('fails')

    b = Tally('決定的: 第2の移行を新版の初期状態から到達する範囲でだけ確かめれば、2回の移行を続けてよい')
    c = Tally('決定的: 第1の移行の像も含めて確かめれば、2回の移行を続けてよい')
    for f, g, m in it.product(det, det, maps):
        if not included(spliced(f, m, g), 0, f, 0):
            continue
        for h, n in it.product(det, maps):
            chain = included(spliced(f, m, spliced(g, n, h)), 0, f, 0)
            if all(included(h, n[s], g, s) for s in reach(g, m[0])):
                b.add(chain, lambda: (show(f), m, show(g), n, show(h)))
            image = set().union(*(reach(g, m[s]) for s in reach(f, 0)))
            if all(included(h, n[s], g, s) for s in image):
                c.add(chain)
    b.report('fails')
    c.report('holds')

    ms = list(choosing(2, 1))
    rng = random.Random(4)
    d = Tally('非決定的: 履歴を増やさない移行なら、m(s) の履歴は s の履歴に含まれる')
    e = Tally('非決定的: m(s) の履歴が s の履歴に含まれれば、移行は履歴を増やさない')
    good = {}
    for f, g, m in it.product(ms, ms, maps):
        if rng.random() > .25:
            continue
        whole = included(spliced(f, m, g), 0, f, 0)
        state = all(included(g, m[s], f, s) for s in reach(f, 0))
        if whole:
            d.add(state, lambda: (show(f), m, show(g)))
            good.setdefault(f, []).append((m, g))
        if state:
            e.add(whole)
    d.report('fails')
    e.report('holds')
    k = Tally('非決定的: 履歴を増やさない移行を2回続けても、履歴は増えない')
    for f in rng.sample(sorted(good, key=show), 150):
        for m, g in rng.sample(good[f], min(20, len(good[f]))):
            for n, h in rng.sample(good.get(g, []), min(20, len(good.get(g, [])))):
                k.add(included(spliced(f, m, spliced(g, n, h)), 0, f, 0),
                      lambda: (show(f), m, show(g), n, show(h)))
    k.report('fails')
    u = Tally('非決定的: 各状態で m(s) ⊆ s、n(t) ⊆ t(第1の移行の像を含む)なら、2回続けても履歴は増えない')
    for f in rng.sample(sorted(good, key=show), 150):
        for m, g in rng.sample(good[f], min(20, len(good[f]))):
            if not all(included(g, m[s], f, s) for s in reach(f, 0)):
                continue
            image = set().union(*(reach(g, m[s]) for s in reach(f, 0)))
            for n, h in rng.sample(good.get(g, []), min(20, len(good.get(g, [])))):
                if all(included(h, n[t], g, t) for t in image):
                    u.add(included(spliced(f, m, spliced(g, n, h)), 0, f, 0))
    u.report('holds')


# --- 5 操作の集合が違う場合 ---------------------------------------------

def interface():
    print('5. 旧版と新版で操作の集合が違う場合')
    ms = list(deterministic(2, 2))
    rng = random.Random(5)
    a = Tally('A1∩A2 と A2∩A3 で一致すれば、A1∩A2∩A3 で一致する')
    b = Tally('A1∩A2 と A2∩A3 で一致すれば、A1∩A3 で一致する')
    sets = [(0,), (0, 1)]
    for f, g, h in (rng.choices(ms, k=3) for _ in range(60000)):
        for x, y, z in it.product(sets, repeat=3):
            i, j = [v for v in x if v in y], [v for v in y if v in z]
            if included(f, 0, g, 0, i) and included(g, 0, h, 0, j):
                a.add(included(f, 0, h, 0, [v for v in i if v in z]))
                b.add(included(f, 0, h, 0, [v for v in x if v in z]),
                      lambda: (x, y, z, show(f), show(g), show(h)))
    a.report('holds')
    b.report('fails')

    c = Tally('旧操作で一致すれば、別の利用者が新操作を挟んでも、旧操作の応答は旧版で許された応答')
    d = Tally('新操作の後の状態が旧版のある到達状態に対応すれば、上が成り立つ')
    old = list(deterministic(2, 1))
    for f, g in it.product(old, ms):
        if not included(tuple((r[0],) for r in g), 0, f, 0):
            continue
        hide = lambda c: c
        # 旧利用者から見た新版: 操作0の前に操作1が何回でも起こる
        def seen(s):
            closure, todo = {s}, [s]
            while todo:
                for _, t in g[todo.pop()][1]:
                    if t not in closure:
                        closure.add(t)
                        todo.append(t)
            return closure
        client = tuple((frozenset(p for u in seen(s) for p in g[u][0]),) for s in range(2))
        ok = included(client, 0, f, 0)
        c.add(ok, lambda: (show(f), show(g)))
        r = largest(tuple((row[0],) for row in g), f)
        if all((t, y) in r for x, y in r for _, t in g[x][1]):
            d.add(ok)
    c.report('fails')
    d.report('holds')

    e = Tally('書き込みの応答が一致すれば、後から「最後の応答」を尋ねる操作を足しても一致する')
    # 状態は (現在の値, 最後の応答)。操作 0,1 は書き込み、2 は問い合わせ。
    code = {p: i for i, p in enumerate(it.product(OUT, OUT))}
    keep = [None] * 4
    drop = [None] * 4
    for (cur, last), i in code.items():
        keep[i] = tuple(frozenset([(cur, code[v, cur])]) for v in OUT) + (frozenset([(last, i)]),)
        drop[i] = tuple(frozenset([(cur, code[v, 0])]) for v in OUT) + (frozenset([(last, i)]),)
    assert included(keep, 0, drop, 0, (0, 1))
    e.add(included(keep, 0, drop, 0), '応答の記録を残す版と捨てる版。値だけの状態は一致')
    e.report('fails')


# --- 6 高階 -------------------------------------------------------------

def props(sizes, r, s):
    a, b, c = sizes
    left, right = [len({p[i] for p in q}) for q in (r, s) for i in (0, 1)][::2], \
        [len({p[i] for p in q}) for q in (r, s) for i in (0, 1)][1::2]
    return {name for name, ok in (
        ('Rが左全域', left[0] == a), ('Rが右全域', right[0] == b),
        ('Rが関数的', left[0] == len(r)), ('Rが単射的', right[0] == len(r)),
        ('Sが左全域', left[1] == b), ('Sが右全域', right[1] == c),
        ('Sが関数的', left[1] == len(s)), ('Sが単射的', right[1] == len(s))) if ok}


def split(sizes, to_state):
    """(R;S)→(R;S) の組を、R→R の組と S→S の組に分けられるか。R ⊆ X×Y、S ⊆ Y×Z の全部。

    X と Z の名前の付け替えで移り合うものは1つだけ調べる。"""
    X, Y, Z = map(range, sizes)

    def classes(P, Q, k):
        out = {}
        for r in subsets(it.product(P, Q), 1):
            key = min(tuple(sorted((p[x], y) if k == 0 else (x, p[y]) for x, y in r))
                      for p in it.permutations(P if k == 0 else Q))
            out.setdefault(key, r)
        return list(out.values())

    first, last = classes(X, Y, 0), classes(Y, Z, 1)
    fns = {n: list(it.product(range(n) if to_state else OUT, repeat=n)) for n in set(sizes)}
    eq = frozenset((o, o) for o in OUT)

    @lru_cache(None)
    def arrow(r, n, k):
        t = r if to_state else eq
        rows = [[0] * (k if to_state else len(OUT)) for _ in range(k)]   # rows[y][v]: g(y)=v となる g
        for i, g in enumerate(fns[k]):
            for y in range(k):
                rows[y][g[y]] |= 1 << i
        out = []
        for f in fns[n]:
            m = (1 << len(fns[k])) - 1
            for x, y in r:
                hit = 0
                for u, v in t:
                    if u == f[x]:
                        hit |= rows[y][v]
                m &= hit
            out.append(m)
        return out

    n, k, l = sizes
    for r, s in it.product(first, last):
        a, b, c = arrow(r, n, k), arrow(s, k, l), arrow(frozenset(join(r, s)), n, l)
        ok, back, bad = True, True, None
        for i, want in enumerate(c):
            have, m = 0, a[i]
            while m:
                j = m & -m
                have |= b[j.bit_length() - 1]
                m ^= j
            back &= not have & ~want
            if want & ~have and ok:
                ok, bad = False, (fns[n][i], fns[l][(want & ~have).bit_length() - 1])
        yield r, s, ok, back, bad


def higher():
    print('6. 関数を引数に取る操作(論理関係の合成)')
    X = range(2)
    rels = subsets(it.product(X, X), 1)
    fns = list(it.product(X, repeat=2))
    eq = {(x, x) for x in X}

    def arrow(r, s):
        return {(f, g) for f in fns for g in fns if all((f[x], g[y]) in s for x, y in r)}

    for name, to_state in (('状態 → 出力', False), ('状態 → 状態', True)):
        # 3つの大きさが同じだと、全域で単射な関係が全単射に限られ、条件が弱く見える。
        rows = [(z,) + row for z in ((3, 3, 3), (3, 2, 3), (2, 3, 2), (3, 2, 2), (2, 2, 3)) for row in split(z, to_state)]
        a = Tally(f'{name}: (R→R);(S→S) ⊆ (R;S)→(R;S)')
        b = Tally(f'{name}: (R;S)→(R;S) ⊆ (R→R);(S→S)')
        for z, r, s, ok, back, bad in rows:
            a.add(back)
            b.add(ok, lambda: ('R', sorted(r), 'S', sorted(s), '関数の組', bad))
        a.report('holds')
        b.report('fails')
        enough = []
        table = [(ok, props(z, r, s)) for z, r, s, ok, _, _ in rows]
        names = sorted(set().union(*(has for _, has in table)))
        for k in range(len(names) + 1):
            for c in it.combinations(names, k):
                if not any(set(e) <= set(c) for e in enough) and all(ok for ok, has in table if has >= set(c)):
                    enough.append(c)
        if to_state:
            # 状態→状態の極小の条件には、大きさが小さいための見かけのものが混じる。
            # 使うのは一つだけ: 中間の Y から X と Z への全域関数が両方ある(共通の細分)。
            span = {'Rが単射的', 'Rが右全域', 'Sが左全域', 'Sが関数的'}
            assert all(ok for ok, has in table if has >= span)
            both = [ok for ok, has in table if has >= {'Rが左全域', 'Rが関数的', 'Sが左全域', 'Sが関数的'}]
            print(f'          Y から X と Z への全域関数があるとき: 反例 0')
            print(f'          X → Y → Z の全域関数(移行を2回)のとき: {len(both)} 件中 反例 {both.count(False)}')
            assert False in both
        else:
            print('          十分な条件で極小のもの:')
            for c in enough:
                print('            ' + ' + '.join(c))

    # 操作 F : (状態 → 出力) → 出力。R と S では保たれ、R;S では壊れるもの。
    ops = list(it.product(OUT, repeat=len(fns)))
    at = {f: i for i, f in enumerate(fns)}
    c = Tally('(状態→出力) を取る操作が R と S で保たれれば、R;S でも保たれる')
    keeps = lambda F, G, rel: all(F[at[f]] == G[at[g]] for f, g in rel)
    arrows = {}
    for r, s in it.product(rels, rels):
        arrows[r, s] = (arrow(r, eq), arrow(s, eq), arrow(join(r, s), eq))
    rng = random.Random(6)
    for _ in range(400000):
        r, s = rng.choice(rels), rng.choice(rels)
        F, G, H = rng.choices(ops, k=3)
        p, q, w = arrows[r, s]
        if keeps(F, G, p) and keeps(G, H, q):
            c.add(keeps(F, H, w), lambda: ('R', sorted(r), 'S', sorted(s), F, G, H))
    c.report('fails')


# --- 7 応答が無い場合とコンパイラ ---------------------------------------

def compiler():
    print('7. 応答が無い場合(燃料切れ)と、コンパイラ')
    vals = (None, 0, 1)
    agree = lambda x, y: x is None or y is None or x == y
    below = lambda x, y: x is None or x == y
    a = Tally('「両方が結果を返せば等しい」は合成で閉じる')
    b = Tally('「元が結果を返せば、先も同じ結果を返す」は合成で閉じる')
    for x, y, z in it.product(vals, repeat=3):
        if agree(x, y) and agree(y, z):
            a.add(agree(x, z), (x, y, z))
        if below(x, y) and below(y, z):
            b.add(below(x, z))
    a.report('fails')
    b.report('holds')

    c = Tally('対照: 無応答を常に許す包含を満たす部品は、仕様が答える操作に答える')
    for x, y in it.product(vals, repeat=2):
        if below(x, y) and y is not None:
            c.add(x is not None, (x, y))
    c.report('fails')

    # 内部の一歩を持つ決定的な機械。各状態は (None, t) が内部の一歩、(o, t) が出力。
    n = 2
    cells = list(it.product(vals, range(n)))
    ms = list(it.product(cells, repeat=n))

    def visible(f, s):
        for _ in range(n + 1):
            o, t = f[s]
            if o is not None:
                return o, t
            s = t
        return None

    def silent(f, s):
        out = [s]
        while f[s][0] is None and f[s][1] not in out:
            s = f[s][1]
            out.append(s)
        return out

    def related(f, g, least):
        r = set(it.product(range(n), range(n)))
        while True:
            def ok(x, y):
                o, t = f[x]
                if o is None:
                    ends = silent(g, y) if least == 0 else [
                        e for e in silent(g, g[y][1])] if g[y][0] is None else []
                    return any((t, e) in r for e in ends)
                v = visible(g, y)
                return v is not None and v[0] == o and (t, v[1]) in r
            keep = {p for p in r if ok(*p)}
            if keep == r:
                return r
            r = keep

    def same(f, g):
        x = y = 0
        for _ in range(n * n + 1):
            p, q = visible(f, x), visible(g, y)
            if p is None or q is None:
                return p is q
            if p[0] != q[0]:
                return False
            x, y = p[1], q[1]
        return True

    c = Tally('内部の一歩に0歩以上で対応すれば、出力列と停止が一致する')
    d = Tally('内部の一歩に1歩以上で対応すれば、出力列と停止が一致する')
    e = Tally('一致するなら、1歩以上の対応がある')
    for f, g in it.product(ms, ms):
        s = same(f, g)
        if (0, 0) in related(f, g, 0):
            c.add(s, lambda: (f, g))
        plus = (0, 0) in related(f, g, 1)
        if plus:
            d.add(s, lambda: (f, g))
        if s:
            e.add(plus, lambda: (f, g))
    c.report('fails')
    d.report('holds')
    e.report('fails')

    # 観測の型が違う場合。出力の対応 Q : 元の出力 → 先の出力。
    det = list(deterministic(2, 1))
    f1 = Tally('先の履歴が一致すれば、元の履歴も一致する(出力の対応が単射)')
    f2 = Tally('対照: 出力の対応が単射でなくても、元の履歴が一致する')
    for q in it.product(OUT, repeat=2):
        image = lambda f: tuple(tuple(frozenset((q[o], t) for o, t in c) for c in row) for row in f)
        for f, g in it.product(det, det):
            if included(image(f), 0, image(g), 0):
                (f1 if q[0] != q[1] else f2).add(included(f, 0, g, 0), lambda: (q, show(f), show(g)))
    f1.report('holds')
    f2.report('fails')
    k = Tally('検査に通る入力で一致する二つの元は、先のどの入力でも区別できない')
    ms = list(deterministic(2, 2))
    rng = random.Random(7)
    for f, g in (rng.choices(ms, k=2) for _ in range(20000)):
        if included(f, 0, g, 0, (0,)):
            k.add(included(f, 0, g, 0), lambda: ('操作1は検査に通らない入力', show(f), show(g)))
    k.report('fails')


# --- 8 移行の中断 -------------------------------------------------------

def crash():
    print('8. 1ビットずつ書き換える移行の中断')
    # データ2ビットと予備 k ビット。旧形式は予備が全部0、新形式は予備が全部1。
    # どこで止まっても元の値が読み取れる = 値ごとの途中の状態が互いに素。
    for k in (0, 1, 2, 3):
        bits = 2 + k
        good = []
        for e in it.permutations(range(4)):
            tag = ((1 << k) - 1) << 2
            ends = [e[s] | tag for s in range(4)]

            def place(s, used):
                if s == 4:
                    return True
                stack = [(s, frozenset([s]))]
                others = set(range(s + 1, 4)) | set(ends[s + 1:])
                while stack:
                    v, path = stack.pop()
                    if v == ends[s]:
                        if place(s + 1, used | path):
                            return True
                        continue
                    if len(path) > bits + 2:
                        continue
                    for b in range(bits):
                        w = v ^ (1 << b)
                        if w not in path and w not in used and w not in others:
                            stack.append((w, path | {w}))
                return False
            if len(set(ends) | set(range(4))) == 8 or k == 0:
                if place(0, frozenset()):
                    good.append(e)
        print(f'  予備 {k} ビット: 24通りの新しい符号のうち、中断しても読み取れる移行があるもの {len(good)}'
              + (f'  {good}' if len(good) < 4 else ''))
    a = Tally('移行を済んだデータにもう一度かけても同じ(印なし)')
    b = Tally('移行を済んだデータにもう一度かけても同じ(新旧の印あり)')
    for e in it.permutations(range(4)):
        a.add(all(e[e[s]] == e[s] for s in range(4)), e)
        step = lambda d: d if d[0] else (1, e[d[1]])
        b.add(all(step(step((0, s))) == step((0, s)) for s in range(4)))
    a.report('fails')
    b.report('holds')


# --- 9 以前の交換の定理 -------------------------------------------------

def monoids():
    """単位元が 0 の、大きさ 3 以下のモノイドと、2点の写像全部のモノイド。"""
    for n in (1, 2, 3):
        cells = [(i, j) for i in range(1, n) for j in range(1, n)]
        for row in it.product(range(n), repeat=len(cells)):
            m = {(0, i): i for i in range(n)} | {(i, 0): i for i in range(n)} | dict(zip(cells, row))
            if all(m[m[x, y], z] == m[x, m[y, z]] for x, y, z in it.product(range(n), repeat=3)):
                yield n, m
    maps = [(0, 1), (1, 0), (0, 0), (1, 1)]
    yield 4, {(i, j): maps.index(tuple(maps[j][maps[i][x]] for x in OUT)) for i in range(4) for j in range(4)}


def earlier():
    print('9. 以前の交換の定理を Sim で言い直せるか')
    det = list(deterministic(2, 1))
    pol = [tuple(tuple(c for c in row) for row in p) for p in it.product(
        [(c,) for c in subsets(it.product(OUT, range(2)))], repeat=2)]
    views = list(it.product(range(2), repeat=2))
    keeps = lambda p, f, v, c: all((o, v[t]) in p[v[c]][0] for o, t in f[c][0])
    single = lambda p, s: len(p[s][0]) <= 1
    a = Tally('抽象化 v の下で全接頭辞が仕様に従う = 到達範囲での v のグラフが Sim')
    b = Tally('履歴の包含だけから、指定した抽象化 v の下で仕様に従うことが出る')
    c = Tally('仕様の次の状態が応答で決まれば、履歴の包含 = Sim の存在')
    d = Tally('対照: 次の状態が決まらなくても、履歴の包含 = Sim の存在')
    good = {}
    for p, f in it.product(pol, det):
        inc = included(f, 0, p, 0)
        sim = (0, 0) in largest(f, p)
        narrow = all(len({t for q, t in p[s][0] if q == o}) <= 1 for s in range(2) for o in OUT)
        if narrow:
            c.add(inc == sim)
        for v in views:
            if v[0] != 0:
                continue
            old = all(keeps(p, f, v, x) for x in reach(f, 0))
            graph = {(x, v[x]) for x in reach(f, 0)}
            a.add(old == is_sim(f, p, graph))
            if inc:
                b.add(old, lambda: (show(f), show(p), v))
            if old:
                good.setdefault(p, set()).add((f, v))
    a.report('holds')
    b.report('fails')
    # 操作が1つなら決定的な機械の履歴は1本なので、差は出ない。操作2つ、出力1つ、仕様3状態で調べる。
    still = ((frozenset([(0, 0)]),) * 2,)
    to = [frozenset((0, t) for t in c) for c in subsets(range(3))]
    for row in it.product(to, repeat=5):
        p = ((row[0], row[0]), row[1:3], row[3:5])
        inc, sim = included(still, 0, p, 0), (0, 0) in largest(still, p)
        if any(len(c) > 1 for r in p for c in r):
            d.add(inc == sim, lambda: (show(still), show(p)))
        else:
            c.add(inc == sim)
    c.report('holds')
    d.report('fails')

    e = Tally('以前の exchange の前提 → 新しい exchange の前提と結論')
    g = Tally('新しい exchange の前提 → 以前の exchange の前提')
    for p, fs in good.items():
        old = all(single(p, s) for s in range(2))
        # 履歴ごとに応答が一意: あり得る状態の集合から見て、応答が高々1つ
        seen, todo, new = set(), [frozenset([0])], True
        while todo:
            k = todo.pop()
            if k in seen or not k:
                continue
            seen.add(k)
            outs = {o for s in k for o, _ in p[s][0]}
            new &= len(outs) <= 1
            todo += [frozenset(t for s in k for q, t in p[s][0] if q == o) for o in outs]
        for (f, _), (h, _) in it.product(fs, fs):
            if old:
                e.add(new and included(f, 0, h, 0))
            if new:
                assert included(f, 0, h, 0)
                g.add(old, lambda: ('仕様 ' + show(p)))
    e.report('holds')
    g.report('fails')

    # M1-K4b と K8。部品はモノイドの元、接続は積、観測は積の後の値。
    h = Tally('両側の接続で観測が一致(K8) = 「接続」を操作とする系の履歴の一致')
    i = Tally('後ろの接続だけで一致(K4b) = 後ろの接続だけを操作とする系の履歴の一致')
    j = Tally('後ろの接続だけで一致すれば、両側の接続でも一致する')
    k = Tally('生成元による接続だけを操作にしても、両側の一致と同じ')
    l = Tally('対照: 今の観測が一致すれば、両側の接続でも一致する')
    for n, m in monoids():
        X = range(n)
        gens = min((g for r in range(n + 1) for g in it.combinations(X, r)
                    if closure(m, g) == set(X)), key=len)
        for obs in it.product(OUT, repeat=n):
            def system(labels):
                return tuple(tuple(frozenset([(obs[m[m[u, w], v]], m[m[u, w], v])]) for u, v in labels) for w in X)
            whole = system(list(it.product(X, X)))
            right = system([(0, v) for v in X])
            few = system([(0, 0)] + [(u, 0) for u in gens] + [(0, v) for v in gens])
            for x, y in it.product(X, X):
                both = all(obs[m[m[u, x], v]] == obs[m[m[u, y], v]] for u, v in it.product(X, X))
                back = all(obs[m[x, v]] == obs[m[y, v]] for v in X)
                h.add(both == included(whole, x, whole, y))
                i.add(back == included(right, x, right, y))
                k.add(both == included(few, x, few, y))
                if back:
                    j.add(both, lambda: (n, obs, x, y))
                if obs[x] == obs[y]:
                    l.add(both, lambda: (n, obs, x, y))
    h.report('holds')
    i.report('holds')
    j.report('fails')
    k.report('holds')
    l.report('fails')


def closure(m, gens):
    out = {0}
    while True:
        more = out | {m[x, g] for x in out for g in gens}
        if more == out:
            return out
        out = more


ALL = dict(total=total, choice=choice, spec=spec, migrate=migrate,
           interface=interface, higher=higher, compiler=compiler, crash=crash, earlier=earlier)

if __name__ == '__main__':
    for name in sys.argv[1:] or ALL:
        ALL[name]()
