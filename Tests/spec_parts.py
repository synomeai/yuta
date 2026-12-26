"""Specs that leave the state to the part: every part passes the same laws, and
over random requests every part of Bounded answers as a plain list does."""
import random
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BIN = ROOT / ".lake/build/bin/yuta"
HERE = ROOT / "Examples/One"
QUEUES = (["Line"], ["Halves"], ["Rotation", "Proof"])


def call(folder, names, *run):
    files = [HERE / folder / f"{n}.yuta" for n in names]
    return subprocess.run([BIN, *files, *run], capture_output=True, text=True, timeout=60)


def capacity(c):
    return "One" if c == 1 else f"More({capacity(c - 1)})"


def requests(rng):
    """A capacity, requests, and the log that a plain list gives."""
    c, held, ops, log = rng.randint(1, 4), [], "Start", "Nil"
    for _ in range(rng.randint(4, 14)):
        if rng.random() < 0.6:
            x = rng.choice("ABC")
            ops = f"Enqueue({ops}, {x})"
            if len(held) < c:
                held.append(x)
                log = f"Stored({log})"
            else:
                log = f"Rejected({log}, {x})"
        else:
            ops = f"Dequeue({ops})"
            log = f"Got({log}, {held.pop(0)})" if held else f"Vacant({log})"
    return c, ops, log


def agrees(job):
    part, (c, ops, log) = job
    p = call("Bounded", ["Spec", *part, "History"], "--run", "fromNew", capacity(c), ops)
    assert p.returncode == 0 and p.stdout.splitlines()[0] == log, (part, ops, p.stdout, log)


def checked(job):
    folder, names, says = job
    p = call(folder, names)
    assert p.returncode == 0 and p.stdout.startswith(says), (folder, names, p.stdout)


# What is proved from the laws alone does not need a part; then each part is linked.
parts = [("Bounded", ["Spec", "History", "Client"], "checked, open"),
         ("Loans", ["Spec", "Promises", "Client"], "checked, open")]
parts += [("Bounded", ["Spec", *q, "History", "Client"], "checked\n") for q in QUEUES]
parts += [("Loans", ["Spec", d, "Promises", "Client"], "checked\n") for d in ("Shelf", "Slips")]
rng = random.Random(1)
jobs = [(q, requests(rng)) for q in QUEUES for _ in range(12)]
with ThreadPoolExecutor(4) as pool:
    list(pool.map(checked, parts))
    list(pool.map(agrees, jobs))
print(f"{len(parts)} checks, {len(jobs)} runs agree")
