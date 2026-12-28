"""Run the same Examples in both binaries, one process at a time."""
from pathlib import Path
from os import times as process_times
from subprocess import run
from sys import argv
from time import monotonic
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[3]
if __name__ == "__main__" and len(argv) >= 4:
    root = Path(argv[3]).resolve()
groups = [[f.stem] for f in sorted((root / "Examples").glob("*.yuta"))]
groups += [line.split() for line in """
Bounded/Spec Bounded/Line Bounded/Client Bounded/History
Bounded/Spec Bounded/Halves Bounded/Client
Bounded/Spec Bounded/Rotation Bounded/Proof Bounded/Client
Codegen/Spec Codegen/Direct Codegen/Proof
Word/Word Word/Bytes Outside/System Outside/Tool Outside/World Copy/Wanted Outside/Careful Copy/Copy Copy/Work Copy/Safe Copy/Limits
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
Word/Word Word/Bytes Outside/System Outside/Tool Outside/World Tool/Talk Tool/Steps Tool/Grep
Word/Word Word/Bytes Outside/System Outside/Tool Outside/World Tool/Talk Tool/Steps Count/Count Tool/Decimal Tool/Wc
""".strip().splitlines()]

if (root / "Examples/Parser/Descent.yuta").exists():
    groups = [g for g in groups if not g[0].startswith(("Ring/", "Lending/", "Parser/"))]
    for way in ("Descent", "Machine"):
        for lang in (["Brackets"], ["Yuta", "YutaSets", "Syntax", "YutaAction"]):
            groups.insert(-2, ["Parser/" + part for part in
                               ["Grammar", "Action", "Sets", "Lookahead", "Spec",
                                *lang, way, way + "Proof"]])


def test(binary, group, directory, sources=None):
    sources = sources or root
    paths = [name if name.startswith("--") else sources / "Examples" / (name + ".yuta") for name in group]
    if paths[0] == "--exchange":
        usage = run([binary], capture_output=True, text=True, cwd=root)
        current = "yuta exchange " in usage.stdout + usage.stderr
        if current:
            paths[0] = "exchange"
        # The version suffix changed with the CLI. These are the only
        # versioned names in Queue/Move. Keep the original files intact.
        move = paths[-1].read_text()
        before, after = ("'", "@2") if current else ("@2", "'")
        if before in move:
            paths[-1] = Path(directory) / "Move.yuta"
            paths[-1].write_text(move.replace(before, after))
            print("Queue/Move version suffix", before, "->", after, flush=True)
    cpu = process_times()
    start = monotonic()
    p = run([binary, *paths], capture_output=True, text=True, cwd=root)
    elapsed = monotonic() - start
    after = process_times()
    work = after.children_user + after.children_system - cpu.children_user - cpu.children_system
    output = p.stdout.replace(str(sources), str(root)), p.stderr.replace(str(sources), str(root))
    return elapsed, (p.returncode, *output), work


if __name__ == "__main__":
    old, new = [str(Path(x).resolve()) for x in argv[1:3]]
    previous = Path(argv[4]).resolve() if len(argv) == 5 else root
    seen = {name for group in groups for name in group}
    for f in (root / "Examples").rglob("*.yuta"):
        assert str(f.relative_to(root / "Examples").with_suffix("")) in seen, f
    for name in seen:
        assert name.startswith("--") or (root / "Examples" / (name + ".yuta")).is_file(), name
    times = [0.0, 0.0]
    cpu = [0.0, 0.0]
    diffs = output_changes = 0
    # Exclude first execution after linking (loader and signing costs).
    for binary in (old, new):
        run([binary], capture_output=True, cwd=root)
    for group in groups:
        with TemporaryDirectory(dir=root) as directory:
            left, right = test(old, group, directory, previous), test(new, group, directory)
        for i, result in enumerate((left, right)):
            times[i] += result[0]
            cpu[i] += result[2]
        print(group[-1], *(f"{x:.3f}s/{y[0]}" for x, y, _ in [left, right]), flush=True)
        if left[1][0] != right[1][0]:
            diffs += 1
            print("DIFF", group, left[1], right[1], flush=True)
        elif left[1] != right[1]:
            output_changes += 1
            print("OUTPUT", group, left[1], right[1], flush=True)
        elif left[1][0]:
            print("BOTH", left[1], flush=True)
    print("child CPU seconds", cpu)
    print(len(groups), "groups", times, "status changes", diffs, "output changes at same status", output_changes)
    if diffs:
        raise SystemExit(1)
