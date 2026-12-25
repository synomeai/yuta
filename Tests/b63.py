"""B6.3: compare one yuta script per prefix against physical circular slots."""
import sys
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from random import Random

root = Path(__file__).resolve().parents[1]
cli = root / ".lake/build/bin/yuta-old"
ring = root / "Examples/B63/Ring.yuta"


def call(*args, error=None):
    p = run([cli, *args], capture_output=True, text=True, timeout=30)
    if error:
        assert p.returncode == 1 and error in p.stderr + p.stdout, p
    else:
        assert p.returncode == 0, p
    return p.stdout.strip()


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


if __name__ == '__main__':
    if sys.argv[1:] == ["--vm"]:
        rows = "".join(f"{script}\tLive({state})\n" for _, _, script, state in cases())
        run(["lake", "env", "lean", "--run", "Tests/B63VM.lean"], cwd=root,
            input=rows, text=True, check=True, timeout=600)
        sys.exit(0)


    call("check", ring)
    for entry in ("init", "run"):
        call("run", ring, entry, "Zero", error="unknown constructor")
    assert call("run", ring, "run", "Grow(Put(Begin,A))").startswith("Invalid(")
    total = 0
    for n, k, script, state in cases():
        if k == 0:
            assert call("run", ring, "init", unary(n - 1, "More", "One")) == state
        got = call("run", ring, "run", script)
        assert got == f"Live({state})", (n, k, script, state, got)
        total += 1

    with TemporaryDirectory() as tmp:
        bad = Path(tmp) / "Bad.yuta"
        src = ring.read_text()
        for old, new, error in [
            ("Begin; Grow(Script(T));", "Start(Capacity);", "field must be the parameter"),
            ("Snoc(q,x)", "Snoc(Snoc(q,x),x)", "must be used once"),
            ("Refused(h,x)", "Miss(h)", "must be used once"),
        ]:
            assert old in src
            bad.write_text(src.replace(old, new, 1))
            call("check", bad, error=error)
        # Swapping the segments incorrectly preserves linear usage.
        bad.write_text(src.replace("S(b),w,t,Read", "S(b),t,w,Read"))
        call("check", bad)
        script, state = list(trace(2, "AB-C--"))[-1]
        assert call("run", bad, "run", script) != f"Live({state})"
    print(f"B6.3: {total} prefixes, 4 capacities, invalid inputs and mutations checked")
