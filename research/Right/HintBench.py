"""Run the same Examples in both binaries, one process at a time."""
from pathlib import Path
from subprocess import run
from sys import argv
from time import monotonic

root = Path(__file__).resolve().parents[2]
groups = [[f.stem] for f in sorted((root / "Examples").glob("*.yuta"))]
groups += [line.split() for line in """
Bounded/Spec Bounded/Line Bounded/Client Bounded/History
Bounded/Spec Bounded/Halves Bounded/Client
Bounded/Spec Bounded/Rotation Bounded/Proof Bounded/Client
Codegen/Spec Codegen/Direct Codegen/Proof
Copy/World Copy/Copy Copy/Work Copy/Safe Copy/Make Copy/Limits
Data/Bits
Data/Nat
Data/List
Data/Tree
Data/Spine
Format/Spec Format/Draft
Frame/Spec Frame/Routed
Lending/Spec Lending/Promise Lending/Slips
Lending/Spec Lending/Promise Lending/Slots
Lexer/Spec Lexer/Direct Lexer/Proof
Parser/Grammar Parser/Brackets Parser/Spec Parser/Direct Parser/Proof
Parser/Grammar Parser/Yuta Parser/Spec Parser/Direct Parser/Proof
Policy/Spec Policy/High
Policy/Spec Policy/Low
Queue/Spec Queue/Tagged Queue/Client
--exchange Queue/Spec Queue/Chain -- Queue/Spec Queue/Tagged -- Queue/Move
Ring/Spec Ring/Rotation Ring/Proof
Sort/Spec Sort/Direct Sort/Order
Box/Spec Box/Twice Box/Client
Frame/Spec Frame/Direct
Queue/Spec Queue/Chain Queue/Client
Machine/Spec Machine/Counter
Policy/Spec Policy/Recent
Lending/Shelf
Sort/Spec Sort/Direct
Format/Spec Format/Direct
Format/Spec Format/Rebuild
Loans/Spec Loans/Shelf Loans/Promises Loans/Client
Loans/Spec Loans/Slips Loans/Promises Loans/Client
Word/Word Word/Bytes Tool/Talk Tool/System Tool/Grep
Word/Word Word/Bytes Tool/Talk Tool/System Count/Count Tool/Decimal Tool/Wc
""".strip().splitlines()]


def test(binary, group):
    paths = [name if name.startswith("--") else root / "Examples" / (name + ".yuta") for name in group]
    start = monotonic()
    p = run([binary, *paths], capture_output=True, text=True, cwd=root)
    return monotonic() - start, (p.returncode, p.stdout, p.stderr)


if __name__ == "__main__":
    old, new = argv[1:]
    seen = {name for group in groups for name in group}
    for f in (root / "Examples").rglob("*.yuta"):
        assert str(f.relative_to(root / "Examples").with_suffix("")) in seen, f
    times = [0.0, 0.0]
    diffs = 0
    for group in groups:
        left, right = test(old, group), test(new, group)
        times[0] += left[0]
        times[1] += right[0]
        print(group[-1], *(f"{x:.3f}s/{y[0]}" for x, y in [left, right]), flush=True)
        if left[1] != right[1]:
            diffs += 1
            print("DIFF", group, left[1], right[1], flush=True)
        elif left[1][0]:
            print("BOTH", left[1], flush=True)
    print(len(groups), "groups", times, "differences", diffs)
    if diffs:
        raise SystemExit(1)
