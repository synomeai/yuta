"""Finite counterexamples for the design, independent of any yuta checker."""
from itertools import product


def require(condition):
    if not condition:
        raise AssertionError("unexpected result in finite model")


def dependent_result():
    # Two possible lengths; pop() models an input that can change on each read.
    reread_errors = []
    for first, second in product(range(2), repeat=2):
        stream = iter((first, second))
        n = next(stream)
        buffer = bytes(n)
        witness, value = n, buffer
        require(len(value) == witness)
        if len(buffer) != next(stream):
            reread_errors.append((first, second))
    require(reread_errors == [(0, 1), (1, 0)])
    print("read twice: mismatches", reread_errors, "/ witness retained: 0 of 4")

    # F is an opaque family. Its runtime shape need not reveal the index.
    # A decoder sees only one of two shapes, not the definition of F.
    maps = list(product(range(2), repeat=2))
    def recovers(f, decoder):
        return all(decoder[f[i]] == i for i in range(2))
    recoverable = [f for f in maps if any(recovers(f, d) for d in maps)]
    require(recoverable == [(0, 1), (1, 0)])
    require(not any(all(recovers(f, d) for f in recoverable) for d in maps))
    print("index recoverable with a family-specific decoder: 2 of 4; universal decoder: none")


def exported_closure():
    # Providers both expose Unit -> Unit. One owns a single token moved into
    # the closure. Count token consumption, including a dropped closure.
    calls = (0, 1, 2)
    def valid(owns, n):
        return not owns or n == 1
    # Enumerate all client permissions based on the common signature alone.
    policies = [set(n for n, allow in zip(calls, choices) if allow)
                for choices in product((False, True), repeat=len(calls))]
    safe = [p for p in policies if all(valid(owns, n)
            for owns in (False, True) for n in p)]
    require(max(safe, key=len) == {1})
    # Expose the call contract. Verify the provider separately.
    def admissible(owns, contract):
        return all(valid(owns, n) for n in contract)
    once, many = {1}, set(calls)
    require(admissible(True, once) and not admissible(True, many))
    require(admissible(False, many) and admissible(False, once))
    print("same argument/result, maximal common safe calls: {1}; reusable client needs more evidence")


if __name__ == "__main__":
    dependent_result()
    exported_closure()
