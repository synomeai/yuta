"""B6.2 feasibility checks. Each complete history runs inside yuta."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[2]
cli = root / ".lake/build/bin/yuta-old"
switch = root / "Examples/B62/Switch.yuta"
batch = root / "Examples/B62/Batch.yuta"


def invoke(src, arg):
    return run([cli, "run", src, arg], check=True, capture_output=True,
               text=True).stdout.strip()


def check():
    saved = invoke(switch, "Toggle(From(WasOff))")
    assert saved == "TurnedOn(WasOff)"
    resumed = invoke(switch, f"Toggle(Read(From({saved})))")
    whole = invoke(switch, "Toggle(Read(Toggle(From(WasOff))))")
    assert resumed == whole == "TurnedOff(SawOn(TurnedOn(WasOff)))"
    assert invoke(switch, "Read(From(WasOn))") == "SawOn(WasOn)"
    with TemporaryDirectory() as tmp:
        bad = Path(tmp) / "Lost.yuta"
        bad.write_text(switch.read_text().replace("=> toggle(q)", "=> WasOff"))
        p = run([cli, "check", bad], capture_output=True, text=True)
        assert p.returncode != 0 and "q used 0 times" in p.stdout + p.stderr
    print("Switch: split, whole, other initial state and discarded state checked")
    # Two separate C literals. No reuse of a returned right is claimed.
    xs = "PopNext(PopNext(PopNext(Put(PopNext(Put(Put(Put(Start,A),B),C)),C))))"
    assert invoke(batch, xs) == "Empty1"
    print("Batch: eight commands, one invocation, final state Empty1")


if __name__ == "__main__":
    check()
