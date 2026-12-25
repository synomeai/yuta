"""Finite reference check of the three-symbol format in Examples/B28."""
from itertools import product
from pathlib import Path
from subprocess import run

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / ".lake/build/bin/yuta-old"
EXAMPLE = ROOT / "Examples/B28/Upgrade.yuta"


def render(symbols):
    value = "Nil"
    for symbol in reversed(symbols):
        value = f"Cons({symbol}, {value})"
    return value


def expected(xs):
    original = render(xs)
    if not xs:
        reason = "Missing"
    elif xs[0] != "V1":
        reason = "Unknown"
    elif len(xs) == 1:
        reason = "Truncated"
    else:
        updated = render(("V2",) + xs[1:])
        return f"Ok({updated})", updated
    return f"Err({reason}, {original})", original


def main():
    count = 0
    for n in range(5):
        for xs in product(("V1", "V2", "Data"), repeat=n):
            for name, value in zip(("upgrade", "tryUpgrade"), expected(xs)):
                cmd = [CLI, "run", EXAMPLE, name, render(xs)]
                got = run(cmd, check=True, capture_output=True, text=True).stdout.strip()
                if got != value:
                    raise AssertionError((name, xs, value, got))
                count += 1
    print(f"{count} CLI checks passed")


if __name__ == "__main__":
    main()
