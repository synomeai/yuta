"""From EVD: python3 -B research/scripts/language-compare/random_test.py"""
from collections import Counter
from itertools import product
from pathlib import Path
import random
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path("research/scripts/language-evidence").resolve()))
from limit import run

YUTA = "../CMN/.lake/build/bin/yuta"
bits = "AZ"
tables = list(product(bits, repeat=2))


def check(*args, codes=(0,)):
    proc = run([YUTA, *args], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    assert proc.returncode in codes, (args, proc.stdout)
    return proc.stdout


def fun(t):
    return "match x { A => %s; Z => %s; }" % t


def implementations(row):
    return {t for t in tables if all(not c or c == d for c, d in zip(row, t))}


def spec(row):
    laws = " ".join(f"law at{x}: f({x}) == {c};" for x, c in zip(bits, row) if c)
    return "Spec S { data B { A; Z; } fn f(x:B):B; " + laws + " }"


def main(tmp):
    rng = random.Random(227)
    a, b, i, d = (tmp / (name + ".yuta") for name in "abid")
    results, changes = Counter(), Counter()
    for _ in range(72):
        rows = [rng.choices(["", "A", "Z"], k=2) for _ in range(2)]
        if rng.randrange(5) == 0:
            rows[1] = rows[0]
        u, v = map(implementations, rows)
        want = ("equivalent" if u == v else "stronger" if u < v else
                "weaker" if v < u else "incomparable")
        for file, row in zip((a, b), rows):
            file.write_text(spec(row))
            # Have the kernel check all satisfying tables and their proofs.
            for t in sorted(implementations(row)):
                proof = " ".join("law at%s { refl }" % x for x, c in zip(bits, row) if c)
                i.write_text("Impl I : S { fn f(x) { %s } } Proof P : S(I) { %s }" %
                             (fun(t), proof))
                assert check(file, i).strip() == "checked"
        out = check("compare", a, "--", b, codes=(0, 1))
        got = out.splitlines()[0].split(":")[0]
        assert got in (want, "undecided"), (rows, want, out)
        results[got] += 1
    print("order", results, flush=True)

    # Change only the helper behind the model, and add the law being tested.
    for n in range(80):
        t, s, target = rng.choices(tables, k=3)
        kind = ["local", "library", "spec", "generic", "mutual"][n % 5]
        template = "data B { A; Z; } fn g(x:B):B { %s }"
        if kind in ("library", "spec"):
            template = ("Library" if kind == "library" else "Spec") + " D { " + template + " } Spec S { use D;"
        else:
            template = "Spec S { " + template
        template += " fn want(x:B):B { " + fun(target) + " } fn f(x:B):B; "
        a.write_text(template % fun(t) + "}")
        d.write_text(template % fun(s) + "}")
        b.write_text(template % fun(s) + "law l(x:B): f(x) == want(x); }")
        body = "fn f(x) { g(x) }"
        if kind == "generic":
            body = "fn ident[T](x:T):T { x } fn f(x) { ident[B](g(x)) }"
        if kind == "mutual":
            body = ("data U { E; C(V); } data V { D(U); } "
                    "fn get(u:U,x:B): B { match u { E => g(x); C(v) => x; } } fn f(x) { get(E,x) }")
        i.write_text("Impl I : S { " + body + " }")
        for file, table in ((a, t), (d, s)):
            for x, expected in zip(bits, table):
                assert check("run", file, i, "--", "S.f", x).strip() == expected
        out = check("compare", a, i, "--", b, codes=(0, 1))
        h = re.search(r"S.l is false at x = ([AZ])", out)
        if t == target:
            assert not h and out.startswith("undecided"), out
            changes["no witness"] += 1
            continue
        assert h and out.startswith("weaker"), (t, s, target, out)
        j = bits.index(h[1])
        if "no Impl to try" in out:
            assert target[j] != t[j], out
            changes["warning"] += 1
        elif target[j] == t[j]:
            changes["wrong input/" + kind] += 1
        elif t != s:
            changes["different function, valid input"] += 1
        else:
            changes["same function"] += 1
    print("reread", changes)


if __name__ == "__main__":
    Path(".work").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=".work") as folder:
        main(Path(folder))
