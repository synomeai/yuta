"""Exhaustive finite comparisons, independent of Lean reductions."""
import json
from itertools import product

bits = range(2)
masks = range(4)
rels = list(product(masks, repeat=2))
contracts = list(product(masks, rels))


def has(mask, i):
    return bool(mask & (1 << i))


def models(c, r):
    a, g = c
    return all(not has(a, x) or r[x] and not r[x] & ~g[x] for x in bits)


def seq(r, u):
    return tuple((u[0] if has(r[x], 0) else 0) |
                 (u[1] if has(r[x], 1) else 0) for x in bits)


def link(c, d):
    a, g = c
    b, h = d
    return (sum(1 << x for x in bits if has(a, x) and not g[x] & ~b), seq(g, h))


def contracts_check():
    sat = {c: frozenset(r for r in rels if models(c, r)) for c in contracts}
    comp = ref = vacuous = 0
    for c, d in product(contracts, repeat=2):
        a, g = c
        b, h = d
        structural = not b & ~a and all(not has(b, x) or not g[x] & ~h[x] for x in bits)
        if sat[c]:
            assert structural == (sat[c] <= sat[d])
            ref += 1
        elif not structural:
            vacuous += 1
        for r, u in product(sat[c], sat[d]):
            assert seq(r, u) in sat[link(c, d)]
            comp += 1
    for c, d, e in product(contracts, repeat=3):
        assert link(link(c, d), e) == link(c, link(d, e))
    return dict(raw=len(contracts), feasible=sum(bool(v) for v in sat.values()),
                model_classes=len(set(sat.values())), refinement_pairs=ref,
                vacuous_disagreements=vacuous, composition=comp, associativity=len(contracts)**3)


def observations():
    # Which subsets of the four Boolean functions are pointwise constraints?
    functions = list(product(bits, repeat=2))
    graphs = [1 << a | 1 << (2+b) for a, b in functions]
    def allowed(q):
        return sum(1 << i for i, g in enumerate(graphs) if not g & ~q)
    representable = {allowed(q) for q in range(16)}
    for p in range(16):
        h = 0
        for i, g in enumerate(graphs):
            if has(p, i):
                h |= g
        assert (allowed(h) == p) == (p in representable)
    assert 9 not in representable
    return dict(properties=16, pointwise=len(representable))


def evidence():
    tables = set()
    injective = sufficient = 0
    for mask in range(256):
        rows = [x for i, x in enumerate(product(bits, repeat=3)) if has(mask, i)]
        ends = {(s, i) for s, i, p in rows}
        tables.add(frozenset(ends))
        unique = len(rows) == len(ends)
        assert unique == all(sum((s, i, p) in rows for p in bits) <= 1 for s, i in ends)
        injective += unique
        for q in range(256):
            asks = {(s, i, has(q, 4*s + 2*i + p)) for s, i, p in rows}
            factors = len(asks) == len(ends)
            assert factors == all(has(q, 4*s + 2*i) == has(q, 4*s + 2*i+1)
                                  for s, i in ends if (s, i, 0) in rows and (s, i, 1) in rows)
            sufficient += factors
    return dict(tables=256, endpoint_tables=len(tables), lossless_within_table=injective,
                observation_checks=65536, observations_preserved=sufficient)


if __name__ == "__main__":
    print(json.dumps(dict(contracts=contracts_check(), observations=observations(),
                          evidence=evidence()), indent=2))
