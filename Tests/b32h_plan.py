"""Exact residual planning for a complete finite specification. Input i is bit i."""
from functools import cache
from itertools import product, permutations
from collections import Counter
from typing import NamedTuple


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if not sub:
            return
        sub = (sub-1)&mask


def splits(mask):
    for left in subsets(mask):
        right = mask ^ left
        if left and left < right:
            yield left,right


class Cost(NamedTuple):
    width: int       # peak fixed-width message on any edge
    wire: int        # sum of edge widths
    rows: int        # number of input pairs at all join tables
    depth: int       # parallel levels


def dominates(a,b):
    return all(x<=y for x,y in zip(a,b))


def pareto(plans):
    out = {}
    for c,t in plans:
        if any(dominates(d,c) for d in out):
            continue
        out = {d:p for d,p in out.items() if not dominates(c,d)}
        out[c] = t
    return out


class Problem:
    def __init__(self,n,table):
        assert n>1 and len(table)==1<<n
        self.n,self.full,self.table = n,(1<<n)-1,tuple(table)
        self.codes = {}
        self.count = {}
        for part in range(1,self.full+1):
            rows = {}
            enc = {}
            for value in sorted(subsets(part)):
                row = tuple(table[value|r] for r in subsets(self.full^part))
                enc[value] = rows.setdefault(row,len(rows))
            self.codes[part] = enc
            self.count[part] = len(rows)

    def combine(self,l,r,a,b):
        i,j = self.count[l],self.count[r]
        x,y = (i-1).bit_length(),(j-1).bit_length()
        return Cost(max(x,y,a.width,b.width),x+y+a.wire+b.wire,
                    i*j+a.rows+b.rows,1+max(a.depth,b.depth))

    def optimize(self,chain=False,allowed=lambda l,r: True):
        dp = {}
        for m in range(1,self.full+1):
            if m.bit_count()==1:
                dp[m] = {Cost(0,0,0,0):m}
                continue
            dp[m] = pareto((self.combine(l,r,a,b),(s,t)) for l,r in splits(m)
                if (not chain or min(l.bit_count(),r.bit_count())==1) and allowed(l,r)
                for a,s in dp[l].items() for b,t in dp[r].items())
        return dp[self.full]

    def evaluate(self,t):
        if isinstance(t,int):
            return t,Cost(0,0,0,0)
        l,a = self.evaluate(t[0])
        r,b = self.evaluate(t[1])
        assert not l&r
        return l|r,self.combine(l,r,a,b)

    def chain(self,indices):
        t = 1<<indices[0]
        for i in indices[1:]:
            t = (t,1<<i)
        return self.evaluate(t)[1]

    def greedy(self):
        m = 0
        order = []
        while m!=self.full:
            _,i = min((self.count[m|(1<<i)],i) for i in range(self.n) if not m&(1<<i))
            m |= 1<<i
            order.append(i)
        return order,self.chain(order)

    def realize(self,t):
        # Build independent child messages. Only their IDs are available
        # at the next node. A conflict is a certificate of an invalid merge.
        if isinstance(t,int):
            return t,lambda x:self.codes[t][x&t]
        l,f = self.realize(t[0])
        r,g = self.realize(t[1])
        tab = {}
        for x,y in product(subsets(l),subsets(r)):
            key = (self.codes[l][x],self.codes[r][y])
            result = self.table[x|y] if l|r==self.full else self.codes[l|r][x|y]
            assert tab.setdefault(key,result)==result
        assert len(tab)==self.count[l]*self.count[r]
        return l|r,lambda x:tab[f(x),g(x)]

    def adaptive(self):
        # Minimize worst-case reads, then total reads for uniform inputs.
        @cache
        def visit(pool,remaining,budget):
            if len({self.table[x] for x in pool})==1:
                return 0,()
            if not budget:
                return float('inf'),()
            def trial(i):
                a,b = [visit(tuple(x for x in pool if (x>>i)&1==v),remaining^(1<<i),budget-1)
                       for v in (0,1)]
                return len(pool)+a[0]+b[0],(i,a[1],b[1])
            return min(trial(i) for i in range(self.n) if remaining&(1<<i))
        for budget in range(self.n+1):
            total,t = visit(tuple(range(self.full+1)),self.full,budget)
            if total!=float('inf'):
                return budget,total,t
        raise AssertionError("no complete read plan")


def show(t):
    if isinstance(t,int):
        return chr(65+t.bit_length()-1)
    return '('+show(t[0])+show(t[1])+')'


def trees(mask):
    if mask.bit_count()==1:
        yield mask
    for l,r in splits(mask):
        for a,b in product(trees(l),trees(r)):
            yield (a,b)


@cache
def column_count(p,mask):
    rows = {tuple(p.table[i^r] for r in range(1<<p.n) if r&mask==0)
            for i in range(1<<p.n) if i&mask==i}
    return len(rows)


def oracle(p,t):
    # Independent equivalence test: two assignments differ iff a common
    # assignment to the outside can distinguish them.
    def count(mask):
        return column_count(p,mask)
    widths,rows = [],[]
    def walk(s):
        if isinstance(s,int):
            return s,0
        l,a = walk(s[0])
        r,b = walk(s[1])
        widths.extend([(count(l)-1).bit_length(),(count(r)-1).bit_length()])
        rows.append(count(l)*count(r))
        return l|r,1+max(a,b)
    root,depth = walk(t)
    assert root==p.full
    return Cost(max(widths),sum(widths),sum(rows),depth)


def memory(p,t):
    # Atomic table read overwrites its two operands. Inputs fetched on
    # demand. Choose which entire child to evaluate first at every join.
    def visit(node):
        if isinstance(node,int):
            return node,(p.count[node]-1).bit_length(),node
        l,a,s = visit(node[0])
        r,b,t = visit(node[1])
        x,y = (p.count[l]-1).bit_length(),(p.count[r]-1).bit_length()
        ab,ba = max(a,x+b),max(b,y+a)
        return l|r,min(ab,ba),(s,t) if ab<=ba else (t,s)
    _,bits,order = visit(t)
    return bits,order


def simulate(p,order):
    # Independent postorder schedule. Count simultaneously live bits.
    stack = []
    def visit(t):
        if isinstance(t,int):
            stack.append(t)
            return sum((p.count[m]-1).bit_length() for m in stack)
        a = visit(t[0])
        b = visit(t[1])
        stack.append(stack.pop()|stack.pop())
        return max(a,b)
    return visit(order)


def verify_adaptive(p,t):
    lengths = []
    for x,expected in enumerate(p.table):
        pool = set(range(p.full+1))
        path = set()
        node = t
        while node:
            i,l,r = node
            assert i not in path
            path.add(i)
            pool = {y for y in pool if not ((x^y)&(1<<i))}
            node = r if x&(1<<i) else l
        assert {p.table[y] for y in pool}=={expected}
        lengths.append(len(path))
    return max(lengths),sum(lengths)


def check(name,p):
    print(name,'natural',p.chain(range(p.n)),'greedy',p.greedy())
    for chain in (True,False):
        dp = p.optimize(chain)
        if chain:
            scores = []
            for order in permutations(range(p.n)):
                t = 1<<order[0]
                for i in order[1:]:
                    t = (t,1<<i)
                scores.append(oracle(p,t))
        else:
            scores = [oracle(p,t) for t in trees(p.full)]
        unique = set(scores)
        assert set(dp)=={c for c in unique if not any(d!=c and dominates(d,c) for d in unique)}
        for c,t in sorted(dp.items()):
            assert p.evaluate(t)==(p.full,c) and oracle(p,t)==c
            _,fn = p.realize(t)
            assert tuple(map(fn,range(p.full+1)))==p.table
            live,schedule = memory(p,t)
            assert simulate(p,schedule)==live
            print('chain' if chain else 'tree',len(scores),show(t),tuple(c),'live',live,show(schedule))
    w,total,t = p.adaptive()
    assert verify_adaptive(p,t)==(w,total)
    print('adaptive reads',w,total/(1<<p.n),'first',t[:1])


def migrates(old,new,part):
    restore = {}
    return all(restore.setdefault(c,new.codes[part][x])==new.codes[part][x]
               for x,c in old.codes[part].items())


def migrations(a,b):
    joint = Problem(a.n,list(zip(a.table,b.table)))
    for m in a.codes:
        assert migrates(joint,a,m) and migrates(joint,b,m)
        assert joint.count[m]==len(set(zip(a.codes[m].values(),b.codes[m].values())))
    ok = a.optimize(allowed=lambda l,r:migrates(a,b,l) and migrates(a,b,r))
    for c,t in ok.items():
        _,fn = a.realize(t)
        # Freeze old child messages. Replace only the top join, using
        # the old summary partition of each of its two inputs.
        l,_ = a.evaluate(t[0])
        r,_ = a.evaluate(t[1])
        join = {}
        for x,y in enumerate(b.table):
            assert fn(x)==a.table[x]
            assert join.setdefault((a.codes[l][x&l],a.codes[r][x&r]),y)==y
    # If the two originally equal bits at A,D flip together the original
    # pair summarizer observes no change; the rotated goal can tell.
    assert a.codes[9][0]==a.codes[9][9] and b.table[0]!=b.table[9]
    print('old contracts portable',[(show(t),tuple(c)) for c,t in ok.items()])
    for t in joint.optimize().values():
        for target in (a,b):
            # Migrate a snapshot at any internal boundary, then use
            # the new provider on every possible outside input.
            def walk(s):
                if isinstance(s,int):
                    return s
                mask = walk(s[0]) | walk(s[1])
                decode = {}
                for x in subsets(mask):
                    code = joint.codes[mask][x]
                    assert decode.setdefault(code,target.codes[mask][x]) == target.codes[mask][x]
                return mask
            assert walk(t)==joint.full
    check('joint',joint)


def partial():
    # A '?' output may be chosen once at synthesis time. Compare all
    # completions with optimizing each boundary independently.
    stats = Counter()
    tables = {bits:Problem(3,bits) for bits in product(range(2),repeat=8)}
    values = {bits:min(p.optimize()) for bits,p in tables.items()}
    for spec in product(range(3),repeat=8):
        options = list(product(*[(0,1) if x==2 else (x,) for x in spec]))
        first,best = values[options[0]],min(values[o] for o in options)
        stats['specs']+=1
        stats['improve']+=best<first
        minima = {m:min(tables[v].count[m] for v in options) for m in range(1,7)}
        stats['incompatible']+=not any(all(tables[o].count[m]==minima[m]
                                for m in range(1,7)) for o in options)
        stats['fixed_tree_conflict']+=not any(all(tables[o].count[m]==minima[m]
                                for m in (1,2,3,4)) for o in options)
        stats['width_better']+=best.width<first.width
    print('partial',dict(stats))
    assert tuple(stats[k] for k in ('specs','improve','width_better','incompatible','fixed_tree_conflict'))==(
        6561,4086,1902,1268,628)


def equal(x):
    return int(x&7==x>>3)


def changed(x):
    return int((x&7)==(((x>>4)&3)|(((x>>3)&1)<<2)))


def mux(x):
    return (x >> ((x>>4)&3)) & 1


def placement(p):
    # Two designated sites. Disallow any mixed proper subtree.
    def legal(l,r):
        m = l|r
        return m&7==0 or m&56==0 or (l,r)==(7,56)
    restricted = p.optimize(allowed=legal)
    assert min(restricted)==Cost(3,16,88,3)
    print('two sites',[(show(t),tuple(c)) for c,t in restricted.items()])


def scale():
    p = Problem(10,[int(x>>5==(x&31)) for x in range(1024)])
    opts = p.optimize()
    assert set(opts)=={Cost(1,18,36,4)}
    _,fn = p.realize(next(iter(opts.values())))
    assert all(fn(x)==y for x,y in enumerate(p.table))
    print('10 inputs',p.chain(range(10)),[(show(t),tuple(c)) for c,t in opts.items()])


if __name__=='__main__':
    a,b,c = [Problem(6,list(map(f,range(64)))) for f in (equal,changed,mux)]
    trap = Problem(4,[int(i in (2,4)) for i in range(16)])
    assert min(trap.optimize(True)).width==1 and trap.greedy()[1].width==2
    check('trap',trap)
    check('equal',a)
    placement(a)
    check('mux',c)
    migrations(a,b)
    partial()
    scale()
