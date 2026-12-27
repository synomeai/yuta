"""Compare current yuta against a saved pre-change binary, from the repository root."""
from collections import Counter
from pathlib import Path
import random
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from random_test import bits, fun, implementations, spec, tables
from limit import run

BEFORE, NOW = sys.argv[1], ".lake/build/bin/yuta"


def invoke(binary, *args, codes=(0,)):
    p = run([binary, *args], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    assert p.returncode in codes, (args, p.stdout)
    return p.stdout.strip()


def verdict(text):
    return text.splitlines()[0].split(":")[0]


def compare(a, b, *model):
    return [invoke(exe, "compare", a, *model, "--", b, codes=(0, 1)) for exe in (BEFORE, NOW)]


def test(tmp):
    a, b, i, d, p = (tmp / (name + ".yuta") for name in "abidp")
    orders, changes, indexed = Counter(), Counter(), Counter()
    rng = random.Random(9001)
    for n in range(160):
        rows = [rng.choices(["", "A", "Z"], k=2) for _ in range(2)]
        if rng.randrange(5) == 0:
            rows[1] = rows[0]
        u, v = map(implementations, rows)
        truth = ("equivalent" if u == v else "stronger" if u < v else
                 "weaker" if v < u else "incomparable")
        for path, row in zip((a, b), rows):
            path.write_text(spec(row))
            for t in sorted(implementations(row)):
                proof = " ".join("law at%s { refl }" % x for x, c in zip(bits, row) if c)
                i.write_text("Impl I : S { fn f(x) { %s } } Proof P : S for I { %s }" %
                             (fun(t), proof))
                assert invoke(NOW, path, i) == "checked"
        old, new = map(verdict, compare(a, b))
        assert new == truth, (n, rows, truth, old, new)
        orders[old, new] += 1
    print("order", orders, flush=True)

    # Same five model shapes as the first investigation, with extra indirections.
    for n in range(320):
        t, s, target = rng.choices(tables, k=3)
        kind = ["local", "library", "spec", "generic", "mutual"][n % 5]
        template = "data B { A; Z; } fn g(x:B):B { %s }"
        name = "g"
        for depth in range(rng.randrange(4)):
            template += f" fn step{depth}(x:B):B {{ {name}(x) }}"
            name = f"step{depth}"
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
        i.write_text("Impl I : S { " + body.replace("g(x)", name + "(x)") + " }")
        for path, table in ((a, t), (d, s)):
            for x, expected in zip(bits, table):
                assert invoke(NOW, "run", path, i, "--", "S.f", x) == expected
        old, new = compare(a, b, i)
        assert verdict(new) == verdict(old), (n, old, new)
        if t == target:
            assert verdict(new) == "undecided" and "is false" not in new, new
            changes["no counterexample"] += 1
            continue
        assert verdict(new) == "weaker", new
        for key, msg in (("old", old), ("new", new)):
            h = re.search(r"S.l is false at x = ([AZ])", msg)
            assert h, msg
            j = bits.index(h[1])
            changes[key + " wrong input"] += (target[j] == t[j])
            changes[key + " wrong note"] += (("no Impl to try" in msg) != (t != s))
        # Also check equality to the observed result by reflexivity in the first Spec.
        x = re.search(r"is false at x = ([AZ])", new)[1]
        p.write_text("Proof Q : S for I { law observed: f(%s) == %s { refl } }" % (x, t[bits.index(x)]))
        assert invoke(NOW, a, i, p) == "checked"
        changes["displayed"] += 1
    print("models", changes, flush=True)
    assert not changes["new wrong input"] and not changes["new wrong note"]

    for n in range(72):
        size = rng.randrange(8)
        mode = rng.choice(["", "ghost", "erase", "index"])
        right, wrong = rng.sample("AZ", 2)
        head = ("Spec S { data N { 0; S(N) = 1; } data B { A; Z; } "
                f"data D(N) {{ W({mode} n:N):D(n); }} fn f:B; ")
        a.write_text(head + "}")
        b.write_text(head + f"law l(h:D({size})): f == {right}; }}")
        i.write_text("Impl I : S { fn f { %s } }" % wrong)
        assert invoke(NOW, "run", a, i, "--", "S.f") == wrong
        old, new = compare(a, b, i)
        assert verdict(new) == verdict(old) == "weaker" and f"is false at h = W({size})" in new, new
        for exe in (BEFORE, NOW):
            text = invoke(exe, "fill", b)
            assert "// needed," in text, text
            p.write_text(text)
            assert invoke(exe, b, p) == "checked"
        indexed[mode or "ordinary"] += 1
    print("indexed", indexed)


if __name__ == "__main__":
    Path(".work").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=".work") as folder:
        test(Path(folder))
