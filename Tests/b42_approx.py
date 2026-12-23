"""B4.2j-l: finite oracles and a bounded-width elimination experiment."""
from itertools import product
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from b42_relations import SPEC, PROOF, NAMES, VM, fill


def recipient(tmp):
    impl, proof = tmp/"Impl.yuta", tmp/"Proof.yuta"
    universe = set(product((0,1), repeat=3))
    accepted = set()
    for x,y,b in universe:
        impl.write_text(fill(zip(NAMES, (("A","src")[x],("A","src")[y],"B","B"))))
        proof.write_text(PROOF.replace("whole A",("fields","whole")[b]+" A"))
        p = subprocess.run([VM,"verify",SPEC,impl,proof], capture_output=True,timeout=30)
        assert p.returncode in (0,1)
        if p.returncode == 0:
            accepted.add((x,y,b))
    # Probe only two successes, retain a cheap necessary use bound.
    lo = {(0,0,0),(1,0,1)}
    hi = {(x,y,b) for x,y,b in universe if x+y <= 1}
    assert lo < accepted < hi
    stats = {k:0 for k in ("empty","safe","counterexample","unknown")}
    rows = sorted(universe)
    for mask in range(256):
        d = {x for i,x in enumerate(rows) if mask >> i & 1}
        if not d:
            decision = "empty"
        elif d <= lo:
            decision = "safe"
            assert d <= accepted
        elif d - hi:
            decision = "counterexample"
            assert d - accepted
        else:
            decision = "unknown"
        stats[decision] += 1
        for i in range(3):
            # A singleton upper projection alone cannot certify existence.
            if d & lo and len({z[i] for z in d & hi}) == 1:
                assert {z[i] for z in d & accepted} == {z[i] for z in d & hi}
    assert stats == dict(empty=1,safe=3,counterexample=192,unknown=60)
    print("recipient",stats)


def join(p,q):
    return frozenset((a,b) for a,h in p for k,b in q if h==k)


def bands():
    pairs = list(product((0,1),repeat=2))
    rels = [frozenset(p for i,p in enumerate(pairs) if m>>i & 1) for m in range(16)]
    states = [(l,r,u) for l in rels for r in rels if l<=r for u in rels if r<=u]
    counts = [0]*3
    for (l,r,u),(a,b,c) in product(states,repeat=2):
        assert join(l,a) <= join(r,b) <= join(u,c)
        if u <= a:
            assert r <= b
            counts[0] += 1
        elif l - c:
            assert r - b
            counts[1] += 1
        else:
            counts[2] += 1
    print("band pairs",len(states)**2,"replacement yes/no/unknown",counts)


def eliminate(steps):
    # Boundary state is the running XOR. The final relation keeps both
    # endpoints, never the exponentially many internal assignments.
    rel = frozenset([(0,0),(1,1)])
    for choices in steps:
        rel = join(rel, {(h,h^x) for h in (0,1) for x in choices})
    return rel


def chains():
    options = ((),(0,),(1,),(0,1))
    for steps in product(options,repeat=5):
        exact = set()
        for xs in product(*steps):
            for start in (0,1):
                exact.add((start,start ^ (sum(xs)%2)))
        assert eliminate(steps)==exact
    assert len(eliminate([(0,1)]*1000)) == 4
    # Repeating one decision twice is NOT two independent steps.
    shared = {(a,a^x^x) for a,x in product((0,1),repeat=2)}
    assert shared < eliminate([(0,1)]*2)
    print("1024 small chains agree, 1000-step chain, shared-choice counterexample")


if __name__=="__main__":
    with TemporaryDirectory() as folder:
        recipient(Path(folder))
    bands()
    chains()
