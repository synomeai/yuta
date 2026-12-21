"""R1: enumerate all nonempty menus on three outcomes, excluding empty moves."""
from itertools import product, combinations
from collections import Counter

W = range(3)
views = [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(0,1,2)]
def support(bits):
    return frozenset(x for x in W if bits & (1<<x))
subsets = [support(i) for i in range(8)]
menus = [tuple(a for i,a in enumerate(subsets[1:]) if k & (1<<i)) for k in range(1,128)]
def minimal(m):
    return tuple(a for a in m if not any(b < a for b in m))

def analyze():
    forward, backward, cost = {}, {}, Counter()
    failures = checks = bad_pairs = 0
    for m in menus:
        base = minimal(m)
        win = tuple(any(a <= g for a in m) for g in subsets)
        assert forward.setdefault(base,win)==win and backward.setdefault(win,base)==base
        edges = {pair for a in base for pair in combinations(sorted(a),2)}
        valid = []
        for view in views:
            proper = all(view[x]!=view[y] for x,y in edges)
            if proper:
                valid.append(len(set(view)))
            policies = list(product(range(2),repeat=len(set(view))))
            first = None
            for g in product(range(4),repeat=3):
                # Bit i of g[x] says that choice i is accepted in world x.
                local = any(all(g[x] for x in a) for a in m)
                global_ok = any(all(g[x] & (1<<p[view[x]]) for x in a)
                                for p in policies for a in m)
                assert local or not global_ok
                checks += 1
                if local and not global_ok:
                    failures += 1
                    first = first or g
            assert proper == (first is None)
            bad_pairs += first is not None
        cost[min(valid)] += 1
    print("menus,distinct win,checks,invalid pairs,false positives",len(menus),
          len(backward),checks,bad_pairs,failures)
    print("minimum symbols",sorted(cost.items()))
    assert len(backward)==18 and checks==40640
    # Triangle: each pair of worlds can arise together. No one-bit encoding works.
    triangle = (subsets[3],subsets[5],subsets[6])
    assert all(any(len({v[x] for x in a})==1 for a in triangle) for v in views[:-1])

if __name__=="__main__":
    analyze()
