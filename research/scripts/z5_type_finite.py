"""Independent, bounded checks of state contracts and information loss."""
from itertools import product
import json


def states():
    # Two states and two values. None denotes a failed operation.
    outputs = list(product(range(2), repeat=2))
    cmds = list(product([None] + outputs, repeat=2))
    posts = list(product(range(16), repeat=2))

    def wp(c, q, s):
        return c[s] is not None and bool(q[s] & (1 << outputs.index(c[s])))

    def legal(c, p, q):
        return all(wp(c, q, s) for s in p)

    replacements = vacuous = preserved = 0
    for mask in range(4):
        p = [s for s in range(2) if mask & (1 << s)]
        laws = {c: {q for q in posts if legal(c, p, q)} for c in cmds}
        for c, d in product(cmds, repeat=2):
            total = all(c[s] is not None for s in p)
            same = all(c[s] == d[s] for s in p)
            assert (laws[c] <= laws[d]) == (not total or same)
            replacements += 1
            vacuous += not total
            preserved += total and same
    count = 0
    for c, f, g in product(cmds, repeat=3):
        nxt = (f, g)
        run = [None if r is None else nxt[r[0]][r[1]] for r in c]
        for m in range(16):
            intermediate = sum(1 << k for k, (a, t) in enumerate(outputs)
                               if wp(nxt[a], (m, m), t))
            for s in range(2):
                assert wp(run, (m, m), s) == wp(c, (intermediate, intermediate), s)
                count += 1
    return dict(commands=len(cmds), posts=len(posts), replacement_tests=replacements,
                vacuous=vacuous, total_and_preserved=preserved, wp_sequence=count)


def pairs():
    # Each input owns one distinct object. Observation includes actual identity.
    cases = []
    for i, j in product(range(2), repeat=2):
        uses = [(i, j).count(k) for k in range(2)]
        cases.append(dict(slots=[i, j], uses=uses, linear=uses == [1, 1],
                          preserves_order=(i, j) == (0, 1)))
    assert sum(c['linear'] for c in cases) == 2
    assert sum(c['preserves_order'] for c in cases) == 1
    return cases


def modules():
    # Two slots, each index-only, ghost or live. One forced plan for each
    # consumed slot. Index-only positions in this toy model have two choices.
    cases = ambiguous = 0
    for modes in product(('index', 'ghost', 'live'), repeat=2):
        plans = list(product(*[[0, 1] if m == 'index' else [1] for m in modes]))
        for x, y in product(plans, repeat=2):
            assert all(x[k] == y[k] for k, m in enumerate(modes) if m != 'index')
            assert x == y or 'index' in modes
            cases += 1
            ambiguous += x != y
    return dict(comparisons=cases, distinct_plans=ambiguous)


if __name__ == '__main__':
    print(json.dumps(dict(states=states(), pairs=pairs(), modules=modules()), indent=2))
