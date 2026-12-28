"""Finite deterministic B8 experiments. Run with Python 3.9+."""
from itertools import product
from collections import Counter

def step(table, z):
    node, s = z
    cmd = int(node == "waiting")
    r = table[2*s+cmd]
    reply = bool(r % 2)
    nxt = {"ready":"waiting", "waiting":"done" if reply else "fallback",
           "fallback":"waiting", "done":"ready"}[node]
    return (nxt, r//2), (node, s, cmd, reply)

def diagnose(table):
    seen, log = {}, []
    z = ("ready", 0)
    while z not in seen:
        seen[z] = len(log)
        z, entry = step(table,z)
        log.append(entry)
    i = seen[z]
    cycle = log[i:]
    good = any(cmd and r for _,_,cmd,r in cycle)
    return good, any(r for _,_,_,r in cycle), i, len(cycle), cycle

def providers(n):
    counts = Counter()
    for table in product(range(2*n),repeat=2*n):
        good, raw, i, d, _ = diagnose(table)
        assert i+d <= 4*n
        # Independent recurrence check by visiting done after the transient.
        s, node, visited = 0, 0, False
        for t in range(8*n):
            visited |= t >= 4*n and node == 3
            s, b = divmod(table[2*s+int(node == 1)],2)
            node = [1,2+b,1,0][node]
        assert good == visited
        counts["win" if good else "mistimed" if raw else "silent"] += 1
    print(n,counts)

worlds = list(product(range(2),repeat=2))
def policies(send_x,send_y):
    # A sees x and optionally y. B sees y and optionally x.
    for f in product(range(2),repeat=4 if send_y else 2):
        for g in product(range(2),repeat=4 if send_x else 2):
            yield tuple(1 << (2*f[i if send_y else x]+g[i if send_x else y])
                        for i,(x,y) in enumerate(worlds))

def survey():
    families = [list(policies(*flags)) for flags in [(0,0),(1,0),(0,1)]]
    full, greatest = Counter(), Counter()
    for R in product(range(16),repeat=4):
        # A zero nibble is impossible even for a central strategy.
        label = tuple(any(all(not r or r & b for r,b in zip(R,p)) for p in family)
                      for family in families)
        assert not label[0] or all(label)
        greatest[label] += 1
        if all(R):
            full[label] += 1
    assert sum(full.values()) == 15**4 and sum(greatest.values()) == 16**4
    print("full",full,"greatest",greatest)
    route = (9,9,9,6)
    supports = {sum(1<<i for i,b in enumerate(p) if b & route[i]) for p in families[0]}
    assert 15 not in supports and {7,11,13,14} <= supports

if __name__ == "__main__":
    print("off", diagnose([1,0]))
    for n in range(1,4):
        providers(n)
    survey()
