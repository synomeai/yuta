"""B4.3e follow-up. Exact finite relations and choices before delegation."""
from functools import cache
from itertools import combinations
from completion_split import Arena, Limit


def from_contract(events, observe, accepts, limit=200000):
    """One unknown Boolean action per distinguishable event, not per event.
    accepts(e, action) is the receiver's pointwise postcondition.
    """
    rows = [(e, observe(e)) for e in events]
    a = Arena(dict.fromkeys(x for _, x in rows), limit)
    r = 1
    for e, x in rows:
        for b in (0, 1):
            if not accepts(e, b):
                r = a.meet(r, a.literal(x, 1-b))
    return a, r


def early(a, r, protected, batch):
    """Exactly the joint early assignments retaining every protected profile."""
    p, b = set(protected), set(batch)
    if p & b or not (p | b) <= set(a.names):
        raise ValueError("invalid scopes")
    if not r:
        raise ValueError("empty relation")
    wanted = a.project(r, p)
    available = a.project(r, p | b)
    lost = a.meet(wanted, a.neg(available))
    return a.neg(a.project(lost, b))


def plan(a, r, protected, budget=4096):
    """Maximum number of early coordinates. Limit is a subset test budget."""
    if not r:
        return {"status":"inconsistent"}
    p = set(protected)
    if not p <= set(a.names):
        raise ValueError("unknown observation")
    work = [x for x in a.names if x not in p]
    tests = 0
    try:
        for k in range(len(work), -1, -1):
            for batch in combinations(work, k):
                if tests >= budget:
                    return {"status":"unknown"}
                tests += 1
                safe = early(a, r, p, batch)
                if safe:
                    w = a.pick(safe)
                    return dict(status="exact", pins={x:w[x] for x in batch}, tests=tests)
    except (Limit, RecursionError):
        return {"status":"unknown"}


def interface(a, r, left):
    """Derive the distinct nonempty right requirements indexed by left choices.
    Symbolic Shannon expansion works even with interleaved input ordering.
    Returns pairs (left guard, right requirement), not all completions.
    """
    left = tuple(left)
    indices = {a.pos[x] for x in left}
    @cache
    def go(t):
        if not t:
            return {}
        if t == 1:
            return {1:1}
        i, lo, hi = a.nodes[t]
        l, h = go(lo), go(hi)
        if i in indices:
            return {u:a.node(i,l.get(u,0),h.get(u,0)) for u in l.keys() | h.keys()}
        out = {}
        for u, gl in list(l.items()) + [(0,a.neg(a.project(lo,left)))]:
            for v, gh in list(h.items()) + [(0,a.neg(a.project(hi,left)))]:
                guard = a.meet(gl,gh)
                if guard and (u or v):
                    key = a.node(i,u,v)
                    out[key] = a.apply("or",out.get(key,0),guard)
        return out
    return [(g,u) for u,g in go(r).items()]


def rebuild(a, parts):
    r = 0
    for guard, post in parts:
        r = a.apply("or",r,a.meet(guard,post))
    return r

def independent_plan(a, r, protected, groups, budget=4096):
    """Verify a proposed product before adding independent maxima."""
    if not r:
        return {"status":"inconsistent"}
    p = set(protected)
    groups = [set(g) for g in groups]
    if (set().union(*groups) != set(a.names) or sum(map(len,groups)) != a.n
            or not p <= set(a.names)):
        raise ValueError("invalid partition or observations")
    try:
        projections = [a.project(r,g) for g in groups]
        if a.meet(*projections)!=r:
            return {"status":"coupled"}
        pins = {}
        tests = 0
        for g,part in zip(groups,projections):
            # Mark out-of-scope variables as protected. They are free in part.
            result = plan(a,part,p | (set(a.names)-g),budget-tests)
            if result["status"]!="exact":
                return result
            pins.update(result["pins"])
            tests += result["tests"]
        assert a.project(a.meet(r,a.cube(pins)),p)==a.project(r,p)
        return dict(status="exact",pins=pins,tests=tests)
    except (Limit, RecursionError):
        return {"status":"unknown"}
