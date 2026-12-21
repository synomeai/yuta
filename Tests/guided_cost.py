"""End-to-end samples only. No machine-specific timing assertion."""
from pathlib import Path
from statistics import median
from subprocess import run
from tempfile import TemporaryDirectory
from time import perf_counter_ns

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin/yuta7"


def measure(root, src, count):
    samples = [[], []]
    for i in range(22):  # discard two warm-up pairs, alternate order
        for guided in (i % 2, 1 - i % 2):
            args = ["--guided"] if guided else []
            dst = root / f"{src.stem}-{i}-{guided}"
            start = perf_counter_ns()
            p = run([BIN, *args, src, dst], capture_output=True, text=True, check=True, timeout=30)
            elapsed = perf_counter_ns() - start
            assert f"verified={count}\n" in p.stdout
            if i >= 2:
                samples[guided].append(elapsed / 1e6)
    print(src.name, "baseline / guided median ms:", *(round(median(s), 2) for s in samples))


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        measure(Path(tmp), ROOT / "Examples/A6/Buffer.yuta", 1)
        measure(Path(tmp), ROOT / "Examples/A7/Weak.yuta", 6)
