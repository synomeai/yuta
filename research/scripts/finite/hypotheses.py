"""M0-H01-H05. Small executable countermodels, not a yuta type checker.
Run with Python 3.10 or later. All expectations run even under python -O.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import product


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


# M0-H01: the index of a handle is fixed at binding time. Reading its mutable
# storage is a different operation. A name can abbreviate either expression.
def stable(e, env, path=()):
    op, *args = e
    if op == "alias":
        name, = args
        return name not in path and stable(env[name], env, path + (name,))
    if op == "succ":
        return stable(args[0], env, path)
    return op in ("literal", "snapshot")


def observe(e, env, old, heap):
    op, *args = e
    if op == "alias":
        return observe(env[args[0]], env, old, heap)
    if op == "succ":
        return 1 + observe(args[0], env, old, heap)
    if op == "literal":
        return args[0]
    if op == "snapshot":
        return old
    if op == "load":
        return heap
    raise ValueError(e)


def h01():
    env = {"n": ("snapshot",), "direct": ("load",),
           "indirect": ("alias", "direct"), "loop": ("alias", "loop")}
    heads = [("literal", 0), ("snapshot",), ("load",)]
    heads += [("alias", x) for x in ("n", "direct", "indirect")]
    forms = heads + [("succ", x) for x in heads]
    bad = []
    for e in forms:
        changes = [(a, b) for a, b in product(range(3), repeat=2)
                   if observe(e, env, a, a) != observe(e, env, a, b)]
        check(stable(e, env) == (not changes), (e, changes))
        if e[0] != "load" and changes:
            bad.append(e)
    check(len(bad) == 5, bad)
    check(not stable(("alias", "loop"), env), "cyclic alias")
    # An open parameter is stable after binding, but substituting a read
    # for that parameter would turn succ(n) into an unstable expression.
    open_term = ("succ", ("alias", "n"))
    check(not stable(open_term, {**env, "n": ("load",)}), "raw substitution")
    # Type mentions and ownership transfers have different accounting.
    for mentions, moves in product(range(4), range(3)):
        unrestricted_refs = [("alias", "n")] * mentions
        accepted = all(stable(x, env) for x in unrestricted_refs) and moves == 1
        check(accepted == (moves == 1), (mentions, moves))
    # Non-consuming heap observations still go stale. A snapshot is safe
    # to repeat but must stay attached to the version it describes.
    wrong_versions = 0
    for before, after in product(range(3), repeat=2):
        store = {0: before, 1: after}
        old, new = (0, before), (1, after)
        check(store[old[0]] == old[1] and store[new[0]] == new[1], "version")
        wrong_versions += int(store[new[0]] != old[1])
    check(wrong_versions == 6, "stale facts")
    print("M0-H01: old length wrong for updated handle in 6 of 9 pairs")
    print("M0-H01: 12 forms x 9 state pairs, 5 unstable wrappers missed by shallow check")


# M0-H02: indices in the result type are represented by free local names.
# These operations are restricted to one fresh name per binder.
def free(t):
    op, *args = t
    if op == "F":
        return {args[0]}
    if op == "sigma":
        return free(args[1]) - {args[0]}
    if op == "nat":
        return set()
    raise ValueError(t)


def h02():
    outer = {"m"}
    escapes = ("F", "n")
    packed = ("sigma", "n", escapes)
    check(not free(escapes) <= outer, "escaped witness")
    check(free(packed) <= outer, "sealed result")
    check(not free(("sigma", "m", escapes)) <= outer, "wrong binder")
    # A continuation with a fixed result can keep n local. A continuation
    # returning F(n) directly still leaks the witness.
    def can_return(t):
        return free(t) <= outer
    check(can_return(("nat",)) and not can_return(escapes), "continuation")
    for stream in product(range(3), repeat=2):
        for k in (lambda n, b: len(b), lambda n, b: n + len(b)):
            def run(use_pair):
                events = []
                def read():
                    events.append("read")
                    return stream[len(events) - 1]
                def make(n):
                    events.append("make")
                    return bytes(n)
                def consume(n, b):
                    check(n == len(b), (n, b))
                    events.append("consume")
                    return k(n, b)
                def produce_pair():
                    n = read()
                    return n, make(n)
                def produce_with(continuation):
                    n = read()
                    return continuation(n, make(n))
                if use_pair:
                    pair = produce_pair()
                    value = consume(*pair)
                else:
                    value = produce_with(consume)
                return value, events
            direct = run(False)
            check(run(True) == direct and direct[1] == ["read", "make", "consume"], stream)
    print("M0-H02: 18 fixed-result clients agree; naked F(n) and wrong binder rejected")


# M0-H03: moving a token into a returned closure transfers its obligation.
# A wrapper delegates EACH call to the inner closure. Effects of invoking
# the result are distinct from the parameter's usage inside a single call.
def h03():
    def safe(captures, n):
        return not captures or n == 1

    def contract(captured, inspect_erased, follow_wrappers):
        if captured == "none":
            return "many"
        if isinstance(captured, tuple):
            return contract(captured[1], inspect_erased, True) if follow_wrappers else "many"
        return "once" if inspect_erased or captured == "value" else "many"

    cases = list(product(("none", "value", "evidence"), range(3), range(3)))
    def errors(erased, nested):
        missed = []
        for kind, depth, calls in cases:
            c = kind
            for _ in range(depth):
                c = ("wrapper", c)
            permitted = contract(c, erased, nested) == "many" or calls == 1
            if permitted != safe(kind != "none", calls):
                missed.append((kind, depth, calls))
        return missed

    check(len(errors(False, True)) == 6, "erased closure")
    check(len(errors(True, False)) == 8, "nested closure")
    check(not errors(True, True), "full closure")
    # Check contract refinement at an opaque boundary. A provider must
    # support every use the client is promised, even if its body is hidden.
    once, many = {1}, {0, 1, 2}
    check(once <= many and not many <= once, "provider substitution")
    print("M0-H03: 27 cases, erased-blind 6 errors, wrapper-blind 8, full contract 0")


# M0-H04: two linear assumptions at distinct binder sites prove the very same P.
# Consumption is by site. Treat a sink as a proof-only operation requiring P.
@dataclass(frozen=True)
class Evidence:
    site: str
    proposition: str


def h04():
    a, b = Evidence("a", "P"), Evidence("b", "P")
    terms = [xs for n in range(4) for xs in product((a, b), repeat=n)]
    required = Counter((a, b))
    def accepted(xs):
        return Counter(xs) == required
    def by_proposition(xs):
        return Counter(x.proposition for x in xs) == Counter(("P", "P"))
    wrong = [xs for xs in terms if by_proposition(xs) != accepted(xs)]
    check(wrong == [(a, a), (b, b)], wrong)
    # All proof sinks disappear. The residual executable is the same constant.
    def erase(xs):
        return tuple(x for x in (*xs, 7) if not isinstance(x, Evidence))
    check({erase(xs) for xs in terms} == {(7,)}, "same erasure")
    check(sum(map(accepted, terms)) == 2, "two valid orders")
    # Replacing b by a may preserve the proposition but not the context.
    check(accepted((a,b)) and not accepted((a,a)), "context change")
    # Control: treating two proof terms alike AFTER checking both usages is
    # compatible with the example. No need to compare their internal proofs.
    check(accepted((b,a)) and erase((a,b)) == erase((b,a)), "post-check")
    # A runtime observer must not distinguish two erased witnesses.
    def leaks(observer):
        return len({observer(x) for x in (a,b)}) > 1
    check(leaks(lambda x: int(x.site == "a")) and not leaks(lambda _: 7), "observer")
    # Linear inputs can also be lost by allowing a proof-producing let
    # to turn one erased capability into an unrestricted alias of P.
    # Let h = a in sink(h)^k. Compare local uses with the inlined demands.
    divergence = []
    for k in range(3):
        rhs_uses = Counter((a,))
        inline_uses = Counter([a] * k)
        if rhs_uses != inline_uses:
            divergence.append(k)
        if k == 1:
            check(rhs_uses == inline_uses, "linear let")
    check(divergence == [0, 2], "proof alias")
    print("M0-H04: unrestricted alias of linear evidence loses or repeats obligation for k=0,2")
    print("M0-H04: 15 proof traces, 2 valid, 2 false accepts by proposition, 1 runtime result")


# M0-H05: a finite language of unary definitions: identity, zero, alias.
# A goal asks if writer(i) is definitionally equal to the free variable i.
# 'blocked' means this conversion cannot discharge the goal, not a refutation.
def conversion(env, name, fuel):
    deps = set()
    while True:
        deps.add((name, "open"))
        if not env[name, "open"]:
            return "blocked", deps
        if not fuel:
            return "unknown", deps
        fuel -= 1
        deps.add((name, "body"))
        target = env[name, "body"]
        if target == "id":
            return "equal", deps
        if target == "zero":
            return "blocked", deps
        name = target


def h05():
    # All edits between the 24 environments, including closed-body edits.
    fields = [("writer", "open"), ("writer", "body"),
              ("helper", "open"), ("helper", "body")]
    states = [dict(zip(fields, x)) for x in product((False, True),
              ("helper", "id", "zero"), (False, True), ("id", "zero"))]
    runs = [conversion(env, "writer", 2) for env in states]
    hits = missed = stale_success = 0
    for (old, (result, deps)), (new, (fresh, _)) in product(zip(states, runs), repeat=2):
        changed = {key for key in fields if old[key] != new[key]}
        if not changed & deps:
            hits += 1
            check(result == fresh, (old, new, result, fresh))
        if not changed & {key for key in deps if key[1] == "body"} and result != fresh:
            missed += 1
            stale_success += int(result == "equal")
    check(missed > 0 and hits > len(states), "edits")
    env = {("writer","open"): True, ("writer","body"): "helper",
           ("helper","open"): True, ("helper","body"): "id"}
    check(conversion(env, "writer", 1)[0] == "unknown", "budget")
    check(conversion(env, "writer", 2)[0] == "equal", "retry")
    env["helper","body"] = "writer"
    check(conversion(env, "writer", 16)[0] == "unknown", "cycle")
    # Count work deterministically, on acyclic chains of aliases.
    for depth in (1, 8, 64, 256):
        chain = {}
        for j in range(depth):
            chain[str(j), "open"] = True
            chain[str(j), "body"] = str(j+1) if j+1 < depth else "id"
        result, deps = conversion(chain, "0", depth)
        check(result == "equal" and len(deps) == 2 * depth, "open chain")
        chain["0", "open"] = False
        check(conversion(chain, "0", depth) == ("blocked", {("0", "open")}), "opaque stop")
    print(f"M0-H05: {len(states)**2} transitions, {hits} reusable, {missed} stale with body-only ({stale_success} stale successes), retry OK")


if __name__ == "__main__":
    for probe in (h01, h02, h03, h04, h05):
        probe()
