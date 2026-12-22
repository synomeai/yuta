"""Independent finite checks. No Lean functions or generated tables used."""
from itertools import product, combinations
from collections import Counter


def common(rows):
    out = []
    for column in zip(*rows):
        if len(set(column)) > 1:
            break
        out.append(column[0])
    return tuple(out)


def residual(rows):
    sent = common(rows)
    return sent, tuple(r[len(sent):] for r in rows)


def streaming():
    # Total functions from words of length <= 2 to words of length <= 1.
    # Compare prefixes at the same depth (time supplied by the test).
    universe = [(),(0,),(1,)]
    inputs = universe + list(product((0,1),repeat=2))
    counts = Counter()
    for table in product(universe, repeat=len(inputs)):
        g = dict(zip(inputs,table))
        raw = [tuple(g[p+s] for s in universe) for p in universe[1:]]
        base = common(table)
        forms = [residual(r) for r in raw]
        for row,(sent,rest) in zip(raw,forms):
            assert sent[:len(base)] == base
            assert all(sent+t==u for t,u in zip(rest,row))
            extension = residual(tuple(u[len(base):] for u in row))
            assert (base+extension[0],extension[1])==(sent,rest)
        same = forms[0][1]==forms[1][1]
        # Independent oracle: try every lawful amount sent at either prefix.
        possible = []
        for row in raw:
            possible.append({tuple(u[n:] for u in row)
                             for n in range(len(base),len(row[0])+1)
                             if all(len(u)>=n and u[:n]==row[0][:n] for u in row)})
        assert same == bool(possible[0]&possible[1])
        counts['same raw' if raw[0]==raw[1] else 'only after stripping' if same else 'distinct']+=1
    assert sum(counts.values())==3**7
    print('prefix pairs',dict(counts))


def choices():
    # Three histories, three outputs. Rows are nonempty subsets.
    rows = [frozenset(i for i in range(3) if mask & (1<<i)) for mask in range(1,8)]
    counts = Counter()
    for family in product(rows,repeat=3):
        common_choice = bool(frozenset.intersection(*family))
        pairwise = all(a&b for a,b in combinations(family,2))
        exact = len(set(family))==1
        assert common_choice==any(all(y in row for row in family) for y in range(3))
        assert not exact or common_choice
        counts['identical' if exact else 'common answer despite distinct sets' if common_choice
               else 'pairwise trap' if pairwise else 'incompatible'] += 1
    assert sum(counts.values())==7**3
    print('relations',dict(counts))


def directional():
    # The same second-element contract viewed from opposite input orders.
    # Compute closure of the ambient hole contexts and provide witnesses.
    for k in range(1,6):
        words = [w for n in range(k+1) for w in product((0,1), repeat=n)]
        def answer(w):
            return w[k-1:k]
        left = {tuple(answer(p+t) for t in words) for p in words}
        right = {tuple(answer(t+p) for t in words) for p in words}
        assert len(left)==k+2 and len(right)==2**(k+1)-1
        print('position, left, right',k,len(left),len(right))


if __name__=='__main__':
    streaming()
    choices()
    directional()
