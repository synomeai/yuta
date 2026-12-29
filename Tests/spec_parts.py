"""Specs that leave the state to the part: every part passes the same laws, and
over random requests every part of Bounded answers as a plain list does."""
import random
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BIN = ROOT / ".lake/build/bin/yuta"
HERE = ROOT / "Examples"
QUEUES = (["Line"], ["Halves"], ["Rotation", "Proof"])


def call(folder, names, *run):
    files = [HERE / folder / f"{n}.yuta" for n in names]
    return subprocess.run([BIN, *(["run", *files, "--", *run] if run else files)], capture_output=True, text=True, timeout=60)


def capacity(c):
    return "One" if c == 1 else f"More({capacity(c - 1)})"


def replies(n, steps):
    """The requests `steps`, `-` for Dequeue, and the log that a plain list gives."""
    held, ops, log = [], "Start", "Nil"
    for x in steps:
        if x == "-":
            ops = f"Dequeue({ops})"
            log = f"Got({log}, {held.pop(0)})" if held else f"Vacant({log})"
        else:
            ops = f"Enqueue({ops}, {x})"
            if len(held) < n:
                held.append(x)
                log = f"Stored({log})"
            else:
                log = f"Rejected({log}, {x})"
    return n, ops, log


def requests(rng):
    steps = ["-" if rng.random() >= 0.6 else rng.choice("ABC") for _ in range(rng.randint(4, 14))]
    return replies(rng.randint(1, 4), steps)


def round_trips(n, rng):
    """Fill, reject C, remove the oldest, put C again, drain and miss; three times, then at random."""
    return replies(n, "-" + (("AAB" * n)[:n] + "C-C" + "-" * (n + 1)) * 3 + "".join(rng.choices("ABC---", k=36)))


def agrees(job):
    part, (c, ops, log) = job
    p = call("Bounded", ["Spec", *part, "History"], "fromNew", capacity(c), ops)
    assert p.returncode == 0 and p.stdout.splitlines()[0] == log, (part, ops, p.stdout, log)


def refused(job):
    """A part with one mistake."""
    folder, names, name, old, new, reason = job
    text = (HERE / folder / f"{name}.yuta").read_text()
    assert old in text, (name, old)
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / f"{name}.yuta"
        path.write_text(text.replace(old, new, 1))
        files = [path if n == name else HERE / folder / f"{n}.yuta" for n in names]
        p = subprocess.run([BIN, *files], capture_output=True, text=True, timeout=60)
    assert p.returncode == 1 and reason in p.stderr, (name, new, p.stdout, p.stderr)


def checked(job):
    folder, names, says = job
    p = call(folder, names)
    assert p.returncode == 0 and p.stdout == says, (folder, names, p.stdout)


# What is proved from the laws alone does not need a part; then each part is linked.
parts = [("Bounded", ["Spec", "History", "Client"], 'checked, open: Bounded.State, Bounded.init, Bounded.offer, Bounded.take, Bounded.Holds, Bounded.starts, Bounded.saves, Bounded.refuses, Bounded.reads, Bounded.misses\n'),
         ("Loans", ["Spec", "Promises", "Client"], 'checked, open: Loans.Desk, Loans.Kept, Loans.open, Loans.holder, Loans.lend, Loans.giveBack, Loans.starts, Loans.opens, Loans.lends, Loans.refuses, Loans.returns, Loans.not_lent\n')]
parts += [("Bounded", ["Spec", *q, "History", "Client"], "checked\n") for q in QUEUES]
parts += [("Loans", ["Spec", d, "Promises", "Client"], "checked\n") for d in ("Shelf", "Slips")]
notes = ["Protocol", "Spec", "Safety", "Consequences", "Privacy", "Success"]
parts += [("Notes", notes, 'checked, open: Notes.serve, Notes.conversation\n'), ("Notes", [*notes, "Impl", "Proof", "Run"], "checked\n")]
rng = random.Random(1)
jobs = [(q, requests(rng)) for q in QUEUES for _ in range(12)]
jobs += [(q, round_trips(n, rng)) for q in QUEUES for n in (1, 2, 3, 7)]
RING, SLIPS = ("Bounded", ["Spec", "Rotation", "Proof"], "Rotation"), ("Loans", ["Spec", "Slips"], "Slips")
wrong = [
    (*RING, "S(b), w, t), x)", "S(b), t, w), x)", "type mismatch"),
    (*RING, "e, Snoc(q, x), w)", "e, Snoc(Snoc(q, x), x), w)", "type mismatch"),
    (*RING, "Read(Ring(S(i), k", "Read(Ring(i, k", "type mismatch"),
    (*SLIPS, "Returned(k, remove(d, b))", "Returned(k, d)", "the two sides differ"),
    (*SLIPS, "No => Slip(x, m, remove(r, b))", "No => remove(r, b)", "the two sides differ"),
]
with ThreadPoolExecutor(4) as pool:
    list(pool.map(checked, parts))
    list(pool.map(agrees, jobs))
    list(pool.map(refused, wrong))
print(f"{len(parts)} checks, {len(jobs)} runs agree, {len(wrong)} mistakes refused")
