"""Check the two orders on every small pair of counter transitions."""
from itertools import product
from pathlib import Path
from random import Random
import subprocess
import tempfile

BIN = Path(__file__).resolve().parents[1] / ".lake/build/bin/yuta"
# Zero/positive, positive/zero, positive/positive. Zero/zero always returns.
CASES = [(0, 1), (1, 0), (1, 1)]


def ordered(edges, first):
    return all(e[first] < 0 or (e[first] == 0 and e[1 - first] < 0) for e in edges)


def cycle(edges):
    for a, b in product(range(5), repeat=2):
        seen = set()
        while (a, b) not in seen and max(a, b) < 12:
            seen.add((a, b))
            if not (a or b):
                break
            x, y = edges[2 * (a > 0) + (b > 0) - 1]
            a, b = a + x, b + y
        else:
            if (a, b) in seen:
                return True
    return False


def source(edges, first):
    def call(i):
        x, y = edges[i]
        return "f(%s, %s)" % (["j", "a", "S(a)"][x + 1], ["k", "b", "S(b)"][y + 1])

    def match(axis, left, right):
        arg, pred = [("a", "j"), ("b", "k")][axis]
        return f"match {arg} {{ Z => {left}; S({pred}) => {right}; }}"

    inner = 1 - first
    body = match(first, match(inner, "Z", call(first)), match(inner, call(inner), call(2)))
    return "Spec M { data N { Z; S(N); } fn f(a: N, b: N): N { " + body + " } }"


def main():
    rng = Random(1)
    random = [[(rng.randrange(-a, 2), rng.randrange(-b, 2)) for a, b in CASES]
              for _ in range(10000)]
    good = [es for es in random if any(ordered(es, i) for i in range(2))]
    bad = [es for es in random if all(min(e) < 0 for e in es)]
    for name, accepted in [("fixed order", good), ("per-call order", bad)]:
        loops = sum(map(cycle, accepted))
        print(name, len(random), "made,", len(accepted), "accepted,", loops, "cycles")
        assert (loops == 0) == (name == "fixed order")

    choices = [list(product(range(-a, 2), range(-b, 2))) for a, b in CASES]
    made = accepted = loops = 0
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "Steps.yuta"
        for es in product(*choices):
            cyclic = cycle(es)
            for first in range(2):
                path.write_text(source(es, first))
                result = subprocess.run([BIN, path], capture_output=True, text=True, timeout=10)
                expected = ordered(es, first)
                assert result.returncode == (0 if expected else 1), (path.read_text(), result)
                if expected:
                    assert result.stdout == "checked\n", result
                assert not (cyclic and expected), es
                made += 1
                accepted += expected
                loops += cyclic
    print("yuta", made, "made,", accepted, "accepted,", loops, "cycles, all refused")


if __name__ == "__main__":
    main()
