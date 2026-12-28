"""Generate inputs in the checkout and run the two read-only baselines serially."""
from pathlib import Path
from collections import Counter
import random
import subprocess

ROOT = Path(__file__).resolve().parents[3]
OUT = ROOT / ".lake" / "recorded"
OUT.mkdir(exist_ok=True)
R = random.Random(0x5B02)
BASE = """Library M { data N { Z; S(N); }
fn at0(f: N -> N): N { f(Z) }
fn run1(f: N -> N): N { f(ARG) }
fn test: N { let f: N -> N = fn(a) { OLD };
let f: N -> N = fn(x) { NEW };
at0(fn(u) { match u { Z => match run1(f) { Z => ZERO; S(i) => NEXT; };
  S(h) => DEAD; } }) } }"""

def wrap(n, x="Z"):
    return "S(" * n + x + ")" * n

def pair(i):
    kind = ("branch", "shadow", "dead", "capture")[i % 4]
    arg = wrap(R.randrange(1, 7))
    h = R.randrange(0, 6)
    old = wrap(h)
    extra = R.randrange(1, 6)
    sub = lambda x: "match x { Z => " + wrap(R.randrange(6)) + "; S(k) => " + x + "; }"
    if kind == "branch":
        source = sub(wrap(h, R.choice(["k", "Z", "x"])))
        made = source.replace("S(k) => ", "S(k) => " + "S(" * extra).replace("; }", ")" * extra + "; }")
    elif kind == "shadow":
        source, made = "f(x)", wrap(h + extra)
    elif kind == "capture":
        source, made = "f(x)", "x"
        if arg == old:
            old = wrap(h + 1)
    else:
        source = made = sub(wrap(h, "k"))
    dead = wrap(R.randrange(4), R.choice(["h", "Z", "f(h)"]))
    template = BASE.replace("ARG", arg).replace("OLD", old)
    d = R.randrange(4)
    template = template.replace("ZERO", wrap(d)).replace("NEXT", wrap(d+1, "i"))
    def finish(x, y):
        return template.replace("NEW", x).replace("DEAD", y).replace("\n", " ")
    return kind, finish(source, dead), finish(made, wrap(extra, dead) if kind == "dead" else dead)

def accepted(binary, path):
    p = subprocess.run([ROOT.parent / "four" / binary, path], capture_output=True,
                       text=True, timeout=10)
    if p.returncode == 0 and "checked" in p.stdout:
        return True
    if p.returncode == 1 and "translation differs" in p.stdout + p.stderr:
        return False
    raise RuntimeError((binary, path, p.returncode, p.stdout, p.stderr))

def main():
    totals = Counter()
    paths = [ROOT / "research/scripts/meaning-reread/Reverse.yuta", *sorted((ROOT / "research/scripts/meaning-reread/refused").glob("*.yuta"))]
    bins = ["yuta-main", "yuta-both"]
    for path in paths:
        print(path.stem, [accepted(b, path) for b in bins], flush=True)
    path = OUT / "sample.yuta"
    with (OUT / "pairs.tsv").open("w") as f:
        for i in range(512):
            kind, src, made = pair(i)
            path.write_text(src)
            results = [accepted(b, path) for b in bins]
            totals[kind, *results] += 1
            print(kind, src, made, *map(int, results), sep="\t", file=f)
    print(totals)

if __name__ == "__main__":
    main()
