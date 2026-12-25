"""UK-H3: exchange providers whose state is absent from the public contract."""
from pathlib import Path
from subprocess import run

root = Path(__file__).resolve().parents[1]
cli = root / ".lake/build/bin/yuta-old"
d, bad = root / "Examples/H3", root / "Examples/H3/bad"


def call(*args, error=None):
    p = run([cli, *map(str, args)], cwd=root, text=True, capture_output=True, timeout=60)
    if error is None:
        assert p.returncode == 0 and not p.stderr, p
    else:
        assert p.returncode == 1 and error in p.stderr and not p.stdout, p
    return p.stdout.strip()


def fifo(ops):
    """Independent list model of the public report."""
    text, queue, log = "Begin", [], "Nil"
    for op in ops:
        if op == "-":
            text = f"Get({text})"
            log = f"Read({log}, {queue.pop(0)})" if queue else f"Miss({log})"
        else:
            text = f"Put({text},{op})"
            queue.append(op)
    rest = "End"
    for x in queue:
        rest = f"Held({rest}, {x})"
    return text, f"Done({rest}, {log})"


chain, tagged = (d / "Chain.yuta", d / "ChainProof.yuta"), (d / "Tagged.yuta", d / "TaggedProof.yuta")
spec = d / "Queue.yuta"
for name in ("Store", "Line", "View", "Chain", "Tagged", "observe"):
    assert name not in spec.read_text(), name
for a, b in ((chain, tagged), (tagged, chain)):
    for ops in ("", "-", "AB-", "-AB-C", "ABC---", "AAB-A--C"):
        x, want = fifo(ops)
        got = call("exchange", spec, a[0], b[0], "--proofs", a[1], b[1], "--run", "run", x)
        assert got == want, (ops, got, want)
print("UK-H3: closed histories exchanged in both directions")

shared = d / "Shared.yuta"
call("exchange", shared, chain[0], tagged[0], "--proofs", d / "ChainShared.yuta", d / "TaggedShared.yuta")
tails = [(d / f"{n}Shared.yuta").read_text().split("  define(handle", 1)[1] for n in ("Chain", "Tagged")]
assert tails[0] == tails[1]
print("UK-H3: client theorem over an arbitrary run, same text for both providers")

x, _ = fifo("AB-")
assert call("run", bad / "Newest.yuta", "run", x) == "Done(Held(End, A), Read(Nil, B))"
for proof in (chain[1], *(bad / f"{n}.yuta" for n in ("Fifo", "Same", "Taken", "Direct", "Swap", "Shape"))):
    p = run([cli, "verify", spec, bad / "Newest.yuta", proof], text=True, capture_output=True, timeout=60)
    assert p.returncode == 1 and not p.stdout, (proof, p)
# From the public law, the wrong provider would equate two distinct reports.
call("verify", bad / "Refute.yuta", bad / "Newest.yuta", bad / "Refuted.yuta")
call("verify", bad / "Refute.yuta", chain[0], bad / "Refuted.yuta", error="type mismatch")
print("UK-H3: wrong order rejected, and its law refuted inside yuta")

