"""Integration and negative tests. Run from the project root after lake build."""
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

BIN = Path(".lake/build/bin")
GEN, VM = BIN / "yuta-gen", BIN / "yuta-old"
EX = Path("Examples")


def call(*args, reject=None):
    p = run(args, capture_output=True, text=True, timeout=30)
    if reject is None:
        assert p.returncode == 0, (args, p.stderr)
    else:
        assert p.returncode == 1 and reject in p.stderr, (args, p.stderr)
    return p.stdout.strip()


def files(goal, lib):
    return (EX / goal, *(EX / lib / (n + ".yuta") for n in ("Spec", "Impl", "Proof")))


def replay(tmp):
    parcel = files("B32J/Goal.yuta", "B32J")
    order = files("B31/Order.yuta", "B31/Cells")
    report = call(GEN, "refine", *parcel, "seal")
    assert "linear Packet → List(Mark)" in report and "Cons(B, Cons(A," in report
    assert "second: le" in call(GEN, "refine", *order, "left")
    call(GEN, "refine", *parcel, "deliver", reject="cannot apply")
    call(GEN, "refine", *order, "clear", reject="no eligible rule")
    for i, (fs, first, sample, expected) in enumerate([
        (parcel, "seal", "Cons(B, Nil)", "Cons(B, Cons(A, Cons(B, Nil)))"),
        ((EX / "B32/Summary.yuta", EX / "B30/Format.yuta", EX / "B30/direct/Impl.yuta",
          EX / "B30/direct/Proof.yuta"), "upgrade",
         "Cons(V1, Cons(Data, Nil))", "Cons(V2, Cons(Data, Nil))"),
        (order, "left", "Quad(High, Low, High, Low)", "Quad(Low, Low, High, High)")
    ]):
        full, resumed = tmp / f"full{i}", tmp / f"resumed{i}"
        call(GEN, "prove", *fs, full)
        call(GEN, "prove", *fs, resumed, "--after", first)
        for path in [full, resumed]:
            assert call(VM, "local", *fs, path, sample) == expected
        assert first in (resumed / "Impl.yuta").read_text()
        print(fs[0], "automatic and resumed verified")
    done = tmp / "done"
    call(GEN, "prove", *parcel, done, "--after", "seal", "deliver")
    assert (done / "Impl.yuta").read_bytes() == (tmp / "full0/Impl.yuta").read_bytes()
    # A compatible type can preserve the wrong observation.
    bad = tmp / "Wrong.yuta"
    bad.write_text(parcel[0].read_text().replace("Cons(B,", "Cons(A,"))
    call(GEN, "prove", bad, *parcel[1:], tmp / "wrong", "--after", "seal",
         reject="?next : linear Packet")
    assert not (tmp / "wrong").exists()
    # Recheck the supplied provider, including on resume. No trusted checkpoint.
    loss = tmp / "Loss.yuta"
    loss.write_text(parcel[2].read_text().replace("Cons(B, xs)", "Cons(B, Nil)"))
    call(GEN, "prove", *parcel[:2], loss, parcel[3], tmp / "loss", "--after", "seal",
         reject="must be used once")
    assert not (tmp / "loss").exists()


# One immutable snapshot, q queries, no inter-query mutation.
# Search over projections and possible component boundaries. A producer can
# send a,b,a+b. Receiver has projections and one binary addition.
def candidates(reads, producer, consumer, wire, storage, private=False):
    points = list(product(range(4), repeat=2))
    sums = tuple(a+b for a,b in points)
    cols = dict(a=tuple(a for a,b in points), b=tuple(b for a,b in points), total=sums)
    for bits in product([0,1], repeat=len(cols)):
        keys = tuple(k for k,b in zip(cols,bits) if b)
        messages = list(zip(*(cols[k] for k in keys))) if keys else [()] * len(points)
        if len(set(zip(messages, sums))) != len(set(messages)):
            continue  # no decoder exists
        if private and len(set(zip(sums, messages))) != len(set(sums)):
            continue  # reveals more than the sum
        decoders = [(cols[k], 0) for k in keys]
        decoders += [(tuple(x+y for x,y in zip(cols[i],cols[j])), consumer)
                     for i in keys for j in keys]
        for output, cost in decoders:
            if output != sums:
                continue
            one = producer * ("total" in keys) + wire * len(keys) + cost
            yield (reads * one, keys, "repeat")
            yield (one + storage, keys, "cache")


def placement():
    for args, winner in [
        ((1, 8, 1, 1, 4), (3, ("a","b"), "repeat")),
        ((8, 8, 1, 1, 4), (7, ("a","b"), "cache")),
        ((8, 8, 1, 10, 4), (22, ("total",), "cache")),
        ((8, 8, 1, 1, 4, True), (13, ("total",), "cache")),
    ]:
        actual = min(candidates(*args))
        assert actual == winner, actual
        print(args, actual)


if __name__ == "__main__":
    with TemporaryDirectory() as root:
        replay(Path(root))
    placement()
