"""Information loss in a receiver-side checkpoint. Uses real routing rows."""
from collections import defaultdict
from itertools import product, permutations
from pathlib import Path
from tempfile import TemporaryDirectory
from b42_relations import DRAFT42, NAMES, report, expand, check


def restrict(rows, pins):
    return frozenset(row for row in rows if all(row[k] == v for k,v in pins.items()))


def collisions(pairs):
    groups = defaultdict(set)
    for key, value in pairs:
        groups[key].add(value)
    return sum(len(v)>1 for v in groups.values())


def test(tmp):
    src = tmp/"Route.yuta"
    src.write_text(DRAFT42)
    rows = expand(report(src))
    assert len(rows)==9
    # Evidence is reconstructible in this grammar only, never in general.
    assert collisions((r[:4],r[4:]) for r in rows)==0
    assert collisions((r[4:],r[:4]) for r in rows)>0
    actions = []
    states = []
    for pin in product(*[(None,x,"src") for x in "AABB"]):
        p = {i:v for i,v in enumerate(pin) if v is not None}
        expected = restrict(rows,p)
        args = [z for i,v in p.items() for z in ("--set",NAMES[i],v)]
        if not expected:
            check("goals",src.parent/"Spec.yuta",src,*args,status=1)
            continue
        groups = report(src,*args)
        assert expand(groups)==expected
        explicit = frozenset(h["hole"] for g in groups for h in g["holes"]
                             if h["state"]=="assigned")
        assert explicit == frozenset(NAMES[k] for k in p)
        states.append((expected,explicit))
        for k in p:
            without = {i:v for i,v in p.items() if i!=k}
            actions.append(((expected,k),restrict(rows,without)))
        for order in permutations(p):
            live = rows
            for i in order:
                live = restrict(live,{i:p[i]})
            assert live==expected
    # After first=src, second=A is forced. Explicitly accepting A is
    # indistinguishable until first is withdrawn.
    a,b = {0:"src"}, {0:"src",1:"A"}
    assert restrict(rows,a)==restrict(rows,b)
    assert len(restrict(rows,{}))==9 and len(restrict(rows,{1:"A"}))==6
    assert collisions(states)>0 and collisions(actions)>0
    print("routing: viable snapshots",len(states),"relations",len(set(r for r,_ in states)),
          "explicit ambiguities",collisions(states),"withdraw ambiguities",collisions(actions))

    # Compare all partial assemblers on 3 inputs with two different accepted
    # outcomes. For every answer ask what happens if that answer gets pinned.
    allrows = list(product((None,0,1),repeat=3))
    def available(r):
        return frozenset(x for x in r if x is not None)
    def key(r):
        return tuple(x is not None for x in r),available(r)
    lose = collisions((key(r),tuple(available([x]) for x in r)) for r in allrows)
    assert lose > 0
    print("27 partial assemblers: relation + current observations ambiguous in",lose,"classes")


if __name__=="__main__":
    from b42_relations import SPEC
    with TemporaryDirectory() as d:
        tmp=Path(d)
        (tmp/"Spec.yuta").write_text(SPEC.read_text())
        test(tmp)
