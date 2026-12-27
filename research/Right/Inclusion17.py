"""Run one_limits, then compare the old command with its expected decisions."""
from pathlib import Path
from runpy import run_path
from sys import argv

root = Path(__file__).resolve().parents[2]
old = Path(argv[1]).resolve()
suite = run_path(str(root / "Tests/one_limits.py"))
call = suite["call"]
new = suite["BIN"]


def status(binary, program, args):
    call.__globals__["BIN"] = binary
    return call(program, args)[0]


cases = [(name, src, args, 0) for name, src, args, _ in suite["ACCEPTED"]]
cases += [(name, src, args, 1) for name, src, _, *args in suite["REFUSED"]]
for name in ("refl", "F"):
    for src in (f"fn {name}(n: N): N {{ n }}", f"fn example({name}: N): N {{ Z }}"):
        assert status(new, src, []) == 1
        cases.append((src, src, [], 1))
# U is shared. Its function len acquires another instance in I, C or both.
mutual = next(src for name, src, _, _ in suite["ACCEPTED"]
              if name == "what fills a hole and a type of the Library refer to each other")
for place in ("I", "C", "IC"):
    for typ, value in [("N", "Z"), ("P[N]", "P1(Z, P0)")]:
        src = mutual
        for m in place:
            before = "fn inner" if m == "I" else "fn main"
            src = src.replace(before, f"fn extra{m}(): N {{ len[{typ}](P1({value}, P0)) }} " + before)
        assert status(new, src, []) == 0, src
        cases.append((f"extra {place} {typ}", src, [], 0))
losses = []
gains = []
for name, program, args, expected in cases:
    code = status(old, program, args)
    assert code in (0, 1), (name, code)
    if code != expected:
        (losses if code == 0 else gains).append(name)
print(f"{len(cases)} decisions, losses={losses}, gains={gains}")
assert not losses
