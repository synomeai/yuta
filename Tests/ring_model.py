"""A circular buffer with physical slots, the model that `Tests/one.py` compares
Examples/One/Ring with: each prefix of a sequence of operations and its state."""
from random import Random


def unary(n, step="S", base="Z"):
    return (step + "(") * n + base + ")" * n


def queue(xs):
    q = "Empty"
    for x in xs:
        if x is not None:
            q = f"Snoc({q}, {x})"
    return q


def trace(n, ops):
    slots = [None] * n
    head = tail = 0
    history = "Nil"
    script = unary(n - 1, "Grow", "Begin")
    for op in [None, *ops]:
        if op == "-":
            script = f"Get({script})"
            x = slots[head]
            if x is None:
                history = f"Miss({history})"
            else:
                history = f"Read({history}, {x})"
                slots[head] = None
                head = (head + 1) % n
        elif op:
            script = f"Put({script},{op})"
            if slots[tail] is None:
                slots[tail] = op
                tail = (tail + 1) % n
                history = f"Saved({history})"
            else:
                history = f"Refused({history}, {op})"
        left, right = slots[:head], slots[head:]
        counts = head, n - head - 1, left.count(None), right.count(None)
        fields = [*map(unary, counts), queue(right), queue(left), history]
        yield script, "Ring(" + ", ".join(fields) + ")"


def cases():
    rng = Random(63)
    for n in (1, 2, 3, 7):
        # Fill, reject C, remove the oldest, reinsert C, drain and miss.
        cycle = ("AAB" * n)[:n] + "C-C" + "-" * (n + 1)
        ops = "-" + cycle * 3 + "".join(rng.choices("ABC---", k=36))
        for k, (script, state) in enumerate(trace(n, ops)):
            yield n, k, script, state
