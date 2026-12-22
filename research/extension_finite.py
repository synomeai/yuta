"""B2.2b,d,f: explicit sharing, per-path use, independent rewrite heads."""
from itertools import product


def build(n, share):
    # A node is one decision. The environment stays on the call stack.
    # One edge swaps the frame, the other keeps it.
    nodes = []

    def make(depth):
        if not depth:
            nodes.append(None)
        else:
            left = make(depth - 1)
            right = left if share else make(depth - 1)
            nodes.append((left, right))
        return len(nodes) - 1

    make(n)
    return nodes


def run(nodes, bits):
    i = len(nodes) - 1
    frame = (7, 9)
    for bit in bits:
        i = nodes[i][bit]
        if bit:
            frame = frame[::-1]
    assert nodes[i] is None
    return frame


def layouts():
    for n in (1, 2, 4, 8, 12, 16):
        tree, dag = build(n, False), build(n, True)
        assert len(tree) == 2 ** (n + 1) - 1 and len(dag) == n + 1
        for bits in product(range(2), repeat=n):
            expected = (9, 7) if sum(bits) % 2 else (7, 9)
            assert run(tree, bits) == run(dag, bits) == expected
        print(f"depth={n}, nodes={len(tree)}/{len(dag)}, paths={2**n}")


def resources():
    # First and second decisions use a linear ticket 0, 1 or >=2 times.
    # Saturate at two. Check the independent abstraction and a repeated
    # observation of the same stable bit against actual paths.
    passed = stable = lost = 0
    for a, b, c, d in product(range(3), repeat=4):
        clipped = lambda v: min(2, v)
        all_paths = [clipped(x + y) for x in (a, b) for y in (c, d)]
        approx = clipped(min(a, b)+min(c, d)) == clipped(max(a, b)+max(c, d)) == 1
        correlated = a+c == b+d == 1
        assert approx == all(x == 1 for x in all_paths)
        assert not approx or correlated
        passed += approx
        stable += correlated
        lost += correlated and not approx
    assert (passed, stable, lost) == (2, 4, 2)
    print("81 tables: independent=2, repeated=4, false rejections=2")


def rules():
    # Two declarations give Boolean outputs for one Boolean argument.
    # Local acceptance alone says nothing about the overlap.
    rules = list(product(range(2), repeat=2))
    agree = 0
    for f, g in product(rules, repeat=2):
        same = all(len({f[i], g[i]}) == 1 for i in range(2))
        agree += same
        assert same == (f == g)
        table = {(origin, i): op[i] for origin, op in enumerate((f, g)) for i in range(2)}
        assert len(table) == 4
    print(f"16 pairs: distinct heads=16, overlapping compatible={agree}")
    assert agree == 4


if __name__ == "__main__":
    layouts()
    resources()
    rules()
