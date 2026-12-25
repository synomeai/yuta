"""CS4–8. Two worlds, two outputs. Each mask denotes a relation."""
from itertools import combinations, product

relations = range(16)
def total(r):
    return bool(r & 3 and r & 12)

def subset(r, s):
    return r & s == r

def describe(pool):
    result = 0
    for r in pool:
        result |= r
    return result

def realize(domain, goal):
    return {r for r in domain if subset(r, goal)}

def study(domain):
    exact = count = 0
    for n in range(len(domain) + 1):
        for items in combinations(domain, n):
            pool = set(items)
            goal = describe(pool)
            recovered = realize(domain, goal)
            assert pool <= recovered and describe(recovered) == goal
            expressible = False
            for g in relations:
                solutions = realize(domain, g)
                assert subset(goal, g) == (pool <= solutions)
                expressible |= pool == solutions
            assert expressible == (pool == recovered)
            count += 1
            exact += int(expressible)
    assert realize(domain, describe({5, 10})) == domain
    print(f"{len(domain)} candidates: {exact}/{count} pools recoverable")
    return exact

def main():
    domain = {r for r in relations if total(r)}
    assert study(domain) == 10
    assert study({5, 6, 9, 10}) == 10
    # Vary public shape independently of behaviour. A public contract is
    # a partial map from each visible bit to a permitted relation.
    views = [None, *relations]
    def accepts(candidate, spec):
        v, r = candidate
        return total(r) and spec[v] is not None and subset(r, spec[v])
    tests = 0
    for old, new in product(product(range(2), domain), product(range(2), relations)):
        v, r = old
        u, s = new
        preserves = all(not accepts(old, g) or accepts(new, g)
                        for g in product(views, repeat=2))
        assert preserves == (v == u and total(s) and subset(s, r))
        tests += 1
    print(f"{tests} ordered replacements checked against {len(views)**2} contracts")

if __name__ == "__main__":
    main()
