"""Independent finite checks for B3. Requires Python 3.10+."""
from collections import Counter
from itertools import product, combinations


def partitions(n):
    if not n:
        yield ()
        return
    b = 1 << (n - 1)
    for p in partitions(n - 1):
        yield p + (b,)
        for k in range(len(p)):
            yield p[:k] + (p[k] | b,) + p[k+1:]


def factor(n):
    # A set of configurations is a bitset of 2**n bits.
    size = 1 << n
    full = size - 1
    universe = (1 << size) - 1
    parts = list(partitions(n))
    projections = []
    for mask in range(size):
        same = [sum(1 << y for y in range(size) if (x ^ y) & mask == 0)
                for x in range(size)]
        lifted = [0] * (universe + 1)
        for r in range(1, universe + 1):
            bit = r & -r
            lifted[r] = lifted[r ^ bit] | same[bit.bit_length() - 1]
        projections.append(lifted)

    def finest(r):
        blocks = [full]
        for mask in range(1, size // 2):
            if projections[mask][r] & projections[full ^ mask][r] == r:
                blocks = [a for b in blocks for a in (b & mask, b & ~mask) if a]
        return tuple(sorted(blocks))

    def exact(r, p):
        allowed = universe
        for b in p:
            allowed &= projections[b][r]
        return allowed == r

    counts = Counter()
    for r in range(1, universe + 1):
        found = finest(r)
        assert exact(r, found)
        counts[len(found)] += 1
        for p in parts:
            if exact(r, p):
                assert all(any(b & a == b for a in p) for b in found)
    print("partitions",len(parts),"nonempty",universe,"by blocks",sorted(counts.items()))
    # XOR on the first three coordinates. The fourth is unconstrained.
    parity = sum(1 << x for x in range(size) if (x & 7).bit_count() % 2 == 0)
    assert all(projections[(1 << i) | (1 << j)][parity] == universe
               for i,j in combinations(range(n),2))
    assert finest(parity) == (7,8)
    print("parity masks",finest(parity),"all pairs unrestricted")
    # A restriction can join blocks or split them, as can a relaxation.
    def tags(pairs):
        return sum(1 << (a+2*b+4*i+8*j) for a,b in pairs for i,j in product(range(2),repeat=2))
    ordered = tags([(0,1)])
    either = tags([(0,1),(1,0)])
    assert ordered & either == ordered
    assert [finest(r) for r in (ordered,either,universe)] == [(1,2,4,8),(3,4,8),(1,2,4,8)]
    print("successive relaxations",[finest(r) for r in (ordered,either,universe)])


def repairs():
    # Two teams with 3 alternatives each. Check every specification change
    # from the full product and all ways of withdrawing existing options.
    edges = list(product(range(3),repeat=2))
    checked = 0
    for spec in range(512):
        bad = [(i,j) for k,(i,j) in enumerate(edges) if not spec >> k & 1]
        for a,b in product(range(8),repeat=2):
            safe = all(spec >> (3*i+j) & 1 for i,j in edges
                       if not (a >> i & 1) and not (b >> j & 1))
            covered = all((a >> i & 1) or (b >> j & 1) for i,j in bad)
            assert safe == covered
            checked += 1
    print("repairs checked",checked)
    # Withdraw variants to forbid equal tags. Each team must retain a variant.
    choices = []
    for a,b in product(range(3),repeat=2):
        if a | b == 3:
            choices.append((a,b))
    assert choices == [(1,2),(2,1)]
    print("two-tag nonempty repairs",choices)


if __name__ == "__main__":
    factor(4)
    repairs()
