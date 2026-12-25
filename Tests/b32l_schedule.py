"""Finite reference scheduler. Run from the repository root after ExtensionReview."""
from collections import defaultdict, deque
from dataclasses import dataclass
from itertools import permutations, product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory


@dataclass(frozen=True)
class Rule:
    scope: tuple
    yes: frozenset
    unknown: frozenset = frozenset()
    wait_for: tuple = ()

    def __post_init__(self):
        assert len(set(self.scope)) == len(self.scope) and self.scope
        assert set(self.wait_for) <= set(self.scope)
        assert not self.yes & self.unknown
        assert all(len(row) == len(self.scope) for row in self.yes | self.unknown)


class Store:
    """Stable slot IDs. A constraint sleeps until one of its inputs changes."""
    def __init__(self, domains, rules, mode):
        self.d = {k: frozenset(v) for k, v in domains.items()}
        self.rules = list(rules)
        self.watch = {x: [] for x in domains}
        for i, rule in enumerate(rules):
            for x in rule.scope:
                self.watch[x].append(i)
        self.mode = mode
        self.queue = deque(range(len(rules)))
        self.dead = not all(self.d.values())
        self.stats = defaultdict(int)

    def fork(self):
        assert not self.queue and not self.dead
        child = Store.__new__(Store)
        child.d, child.rules = self.d.copy(), self.rules.copy()
        child.watch, child.mode = self.watch, self.mode
        child.queue, child.dead, child.stats = deque(), False, self.stats
        return child

    def wake(self, i):
        if i not in self.queue:
            self.queue.append(i)
            self.stats["wake"] += 1

    def restrict(self, x, values, source=None):
        new = self.d[x].intersection(values)
        if new == self.d[x]:
            return
        self.d[x] = new
        if not new:
            self.dead = True
        for i in self.watch[x]:
            if i != source:
                self.wake(i)

    def resume(self, i, rule):
        # Only previously undecided tuples may change under increased fuel.
        old = self.rules[i]
        if not (old.scope == rule.scope and old.wait_for == rule.wait_for
                and old.yes <= rule.yes and
                rule.unknown <= old.unknown and rule.yes <= old.yes | old.unknown):
            raise ValueError("changed contract: restart from original domains")
        self.rules[i] = rule
        self.wake(i)

    def settle(self, limit=None):
        while self.queue and not self.dead:
            if limit == 0:
                return "paused"
            if limit is not None:
                limit -= 1
            if self.mode == "small":
                i = min(self.queue, key=lambda j: sum(len(self.d[x]) for x in self.rules[j].scope))
                self.queue.remove(i)
            else:
                i = self.queue.popleft() if self.mode == "fifo" else self.queue.pop()
            r = self.rules[i]
            # A suspended rule is still subscribed to every dependency.
            # No dependency outside scope may influence the result.
            if any(len(self.d[x]) != 1 for x in r.wait_for):
                self.stats["suspended"] += 1
                continue
            self.stats["steps"] += 1
            support = [set() for _ in r.scope]
            for row in r.yes | r.unknown:
                self.stats["rows"] += 1
                if all(v in self.d[x] for x, v in zip(r.scope, row)):
                    for s, v in zip(support, row):
                        s.add(v)
            for x, s in zip(r.scope, support):
                self.restrict(x, s, i)
        if self.dead:
            return "conflict"
        if any(len(d) > 1 for d in self.d.values()):
            return "branch"
        if any(tuple(next(iter(self.d[x])) for x in r.scope) in r.unknown for r in self.rules):
            return "pending"
        return "solved"

    def solve(self, order="fewest"):
        status = self.settle()
        if status == "conflict":
            return set(), set()
        if status != "branch":
            item = tuple(next(iter(d)) for d in self.d.values())
            return ({item}, set()) if status == "solved" else (set(), {item})
        self.stats["branches"] += 1
        todo = [x for x, d in self.d.items() if len(d) > 1]
        if order == "fewest":
            key = min(todo, key=lambda x: (len(self.d[x]), -len(self.watch[x])))
        else:
            key = todo[0] if order == "first" else todo[-1]
        answers, pending = set(), set()
        for v in sorted(self.d[key]):
            sub = self.fork()
            sub.restrict(key, [v])
            a, p = sub.solve(order)
            answers.update(a)
            pending.update(p)
        return answers, pending


MODES = ("fifo", "lifo", "small")
ORDERS = ("first", "last", "fewest")


def pair_rules(rows):
    # Left typing, dependent right typing and packed budget. Never use
    # the oracle's fourth column for propagation.
    return [Rule(("x", "y"), *(frozenset(k for k, v in rows.items() if v[i] == mark)
                               for mark in "1?")) for i in range(3)]


def compare_pairs(data):
    count = 0
    for i in range(625):
        rows = dict(zip(product(range(2), repeat=2), data[str(i)], strict=True))
        expected = {k for k,v in rows.items() if v[3] == "1"}
        count += len(expected)
        for mode, order in product(MODES, ORDERS):
            s = Store(dict(x=range(2), y=range(2)), pair_rules(rows), mode)
            assert s.solve(order) == (expected, set())
    print("625 mode combinations, 2500 placements, accepted", count, "9 schedules")
    fuel = [pair_rules(dict(zip([(0,0),(1,0)], data["dep"+str(i)], strict=True))) for i in range(2)]
    for mode in MODES:
        s = Store(dict(x=[0,1], y=[0]), fuel[0], mode)
        assert s.solve() == (set(), {(1,0)}) and s.settle() == "pending"
        for i in (1,2):
            s.resume(i, fuel[1][i])
        assert s.solve() == Store(dict(x=[0,1], y=[0]), fuel[1], mode).solve() == ({(1,0)},set())
        try:
            s.resume(1, fuel[0][1])
        except ValueError:
            pass
        else:
            raise AssertionError("stale domains were reused")
    print("dependent conversion pending → solved; downgrade rejected")
    # Compare eager relational pruning and waiting for type instantiation.
    # Dependent checking has not run yet at this point in the simulated schedule.
    ty = fuel[1][1]
    guarded = Rule(ty.scope, ty.yes, ty.unknown, ("x",))
    delayed = Store(dict(x=[0,1], y=[0]), [guarded], "fifo")
    eager = Store(dict(x=[0,1], y=[0]), [ty], "fifo")
    assert delayed.settle() == "branch" and eager.settle() == "solved"
    assert delayed.solve() == eager.solve() == ({(1,0)}, set())
    assert delayed.stats["suspended"] == 1 and delayed.stats["wake"] == 2
    print("wait for type: 1 suspension, 2 branch-local wakeups, 1 accepted")


def cycles():
    # Every edge has support in an odd binary inequality cycle. No global solution.
    neq = frozenset([(0,1),(1,0)])
    rules = [Rule(tuple(edge), neq) for edge in ("ab","bc","ca")]
    for rs in permutations(rules):
        s = Store(dict.fromkeys("abc", (0,1)), rs, "fifo")
        assert s.settle() == "branch" and s.solve() == (set(), set())
    # A late fact must travel against the original visitation order.
    rules = rules[:2] + [Rule(("c",), frozenset([(0,)]))]
    for rs in permutations(rules):
        s = Store(dict.fromkeys("abc", (0,1)), rs, "fifo")
        assert s.settle(1) == "paused"
        assert s.solve() == ({(0,1,0)},set())
    # Circular demand for an already fixed input is not logical failure.
    for rs in permutations([Rule(("a","b"), neq, wait_for=(x,)) for x in "ab"]):
        s = Store(dict.fromkeys("ab", (0,1)), rs, "fifo")
        assert s.settle() == "branch" and s.stats["suspended"] == 2
        assert s.solve() == ({(0,1),(1,0)},set())
    print("odd cycle, mutual suspension and late fact passed")


def pipeline(arcs, goals, oracle, tried):
    # Layer j contains abstract order matrices numbered by the Lean exporter.
    domains = {f"op{i}": {row[1] for row in rows} for i,rows in arcs.items()}
    domains["s0"] = {0}
    rules = []
    for i, rows in arcs.items():
        domains[f"s{i+1}"] = {row[2] for row in rows}
        rules.append(Rule((f"s{i}", f"op{i}", f"s{i+1}"), frozenset(rows)))
    rules.append(Rule((f"s{len(arcs)}",), frozenset((g,) for g in goals)))
    fixed = None
    for mode, order in product(MODES, ORDERS):
        s = Store(domains, rules, mode)
        assert s.settle(1) == "paused"
        assert s.settle() == "branch"
        if fixed is None:
            fixed = s.d.copy()
        assert s.d == fixed
        solutions, pending = s.solve(order)
        paths = {x[:len(arcs)] for x in solutions}
        assert not pending and paths == oracle and s.d == fixed
        print(mode, order, "splits", s.stats["branches"], "rules", s.stats["steps"],
              "row tests", s.stats["rows"])
    print("oracle", tried, "arcs", sum(map(len, arcs.values())), "accepted", len(oracle))
    target = Path("Examples/B31/Order.yuta")
    lib = [target.parent / "Cells" / name for name in ("Spec.yuta","Impl.yuta","Proof.yuta")]
    with TemporaryDirectory() as tmp:
        for j, path in enumerate(sorted(paths)):
            d = Path(tmp)/str(j)
            run([".lake/build/bin/yuta-gen","prove",target,*lib,d,*path],check=True,capture_output=True)
            run([".lake/build/bin/yuta-old","local",target,*lib,d],check=True,capture_output=True)


def main():
    facts = run(["lake","env","lean","--run","Tests/b32l_facts.lean"],
                text=True,stdout=-1,check=True).stdout
    data, arcs, answers, goals = defaultdict(list), defaultdict(list), set(), set()
    for line in facts.splitlines():
        tag,*fields = line.split()
        if tag == "pair":
            data[fields[0]].append(fields[1])
        elif tag == "arc":
            i,j,op,k = fields
            arcs[int(i)].append((int(j),op,int(k)))
        elif tag == "answer":
            answers.add(tuple(fields))
        elif tag == "goal":
            goals.add(int(fields[0]))
        elif tag == "tried":
            tried = int(fields[0])
        else:
            raise ValueError(line)
    assert tried == 1024 and len(answers) == 5
    cycles()
    compare_pairs(data)
    pipeline(arcs, goals, answers, tried)


if __name__ == "__main__":
    main()
