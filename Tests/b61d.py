"""Replay the same public files across implementations via the product CLI."""
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin/yuta-old"
EX = ROOT / "Examples"


def suite(tmp):
    paths = [tmp / (n + ".yuta") for n in ("Spec", "Impl", "Proof")]
    stats = [0, 0]

    def check(spec, impl, proof, reject=None, sample=()):
        for path, text in zip(paths, (spec, impl, proof)):
            path.write_text(text)
        r = run([BIN, "verify", *paths, *sample[:2]], text=True, capture_output=True, timeout=60)
        if reject is None:
            assert r.returncode == 0 and (not sample or r.stdout.strip() == sample[2]), (r, impl)
        else:
            assert r.returncode == 1 and reject in r.stderr, (reject, r, impl)
        stats[r.returncode] += 1

    def read(folder):
        return [(EX / folder / p.name).read_text() for p in paths]

    s, inline, p = read("B60")
    split = (EX / "B61/Impl.yuta").read_text()
    deep = split.replace("take(q)", "route(q)").replace("fn step(req)", """
      fn reuse route(linear v: Ring(Page)): Result { take(v) }
      fn step(req) { delegate(req) }
      fn reuse delegate(linear msg: Request): Result""").replace("case req", "case msg")
    finer = split.replace("One0(a) => Taken(Empty1, a);",
                          " ".join(f"One0({x}) => Taken(Empty1, {x});" for x in "ABC"))
    for code in (inline, split, deep, finer):
        check(s, code, p, sample=("step","Pop(Full1(C,B))","Taken(One0(C), B)"))
        check(s, code.replace("Taken(One0(a), b)", "Taken(One0(b), a)"), p,
              "take1: symbolic result violates law")
    check(s, finer.replace("Taken(Empty1, C)", "Taken(Empty1, B)"), p,
          "last0: symbolic result violates law")
    check(s, deep.replace("Slots", "Other"), p, "wrong proof provider")
    check(s, deep, p.replace("fields Pop(Empty0)", "whole Pop(Empty0)"), "wrong evidence")
    check(s, deep, p, "unknown function route", sample=("route","Empty0"))
    # A complete implementation cannot fill a gap in the public specification.
    check(s[:s.index("  law take1")]+"}", deep, p[:p.index("  fn take1")]+"}", "invalid law coverage")
    check(s.rstrip()[:-1]+"law dup : step(Pop(x)) = Vacant(x); }", split,
          p.rstrip()[:-1]+"fn dup { fields Pop(x); } }", "invalid law coverage")

    for kind, name, ty in [("Nat","predecessor","Nat"),("List","swapFirst","List(Bit)"),
                            ("Tree","rotateRight","Tree(Bit)")]:
        s, i, p = read("Data/"+kind)
        start = i.index("fn "+name+"(")
        end = i.index(")", start)
        arg = i[start:end].split("(")[1]
        check(s, i[:start]+f"fn {name}(v) {{ helper(v) }} fn reuse helper(linear {arg}: {ty}): {ty}"
              + i[end+1:], p)

    s = """Spec P { inductive Bit { A; B; } inductive Pair { Both(Bit, Bit); }
    fn reuse keep(linear x: Pair): Pair; law id : keep(Both(x,y)) = Both(x,y); }"""
    p = "Proof T : Spec.P for Impl.I { fn id { fields Both(x,y); } }"
    def program(body):
        return "Impl I : Spec.P { fn keep(z) { h(z) } fn reuse h(linear arg: Pair): Pair { "+body+" } }"
    # Exhaust every combination of a correct or wrong first bit at each
    # corner. A mutation at the last corner must also invalidate the proof.
    for mask in range(16):
        arms = []
        for j,(x,y) in enumerate(product("AB",repeat=2)):
            u = ("B" if x=="A" else "A") if mask & (1<<j) else x
            arms.append(f"Both({x},{y}) => Both({u},{y});")
        check(s, program("case arg {"+" ".join(arms)+"}"), p,
              "symbolic result violates law" if mask else None)
    check(s,program("arg"),p)
    same = program("case arg { Both(_,_) => arg; }")
    check(s,same,p,"wrong evidence")
    check(s,same,p.replace("fields","whole"))
    # Exponentially many dynamic calls despite a short acyclic graph.
    tower = " ".join(f"fn reuse g{j}(linear t: Pair): Pair {{ g{j-1}(g{j-1}(t)) }}" for j in range(1,18))
    check(s,program("g17(arg)")[:-1]+"fn reuse g0(linear t: Pair): Pair { t } "+tower+" }",
          p,"replay budget exhausted")
    print(f"B6.1d: {stats[0]} accepted / {stats[1]} rejected")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        suite(Path(tmp))
