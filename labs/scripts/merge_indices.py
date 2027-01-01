"""Compare main and the combined checker on finite families with known answers.

Run from the repository root. Each case is a whole program. Use --dump to
keep the inputs for inspection. A run checks its own expected value.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

MAIN = Path("../SIM/.lake/build/bin/yuta")
MERGED = Path(".lake/build/bin/yuta")
V = "data V(n:N) { E:V(Z); C(index i:N,N,V(i)):V(S(i)); } "


def succ(n, x="Z"):
    return "S(" * n + x + ")" * n


def vec(items):
    return "C(%s,%s,%s)" % (succ(len(items)-1), succ(items[0]), vec(items[1:])) if items else "E"


def cases():
    # At an open subject a catch-all for an impossible row cannot change
    # the equation arguments, or the two eliminators cease to compute alike.
    le = ("data Le(a:N,b:N) { LZ(index b:N):Le(Z,b); "
          "LS(index a:N,index b:N,Le(a,b)):Le(S(a),S(b)); } ")
    for pat, value, bad in product(("_", "LS(i,j,r)"), ("Z", "S(Z)"), (False, True)):
        other = "S(Z)" if value == "Z" else "Z"
        src = (le + f"fn f(index n:N,h:Le(n,Z)):N {{ match h {{ LZ(x) => {value}; {pat} => {other}; }} }} "
               f"fn g(index n:N,h:Le(n,Z)):N {{ match h {{ LZ(x) => {other if bad else value}; }} }} "
               "law same(index n:N,h:Le(n,Z)):f(n,h)==g(n,h) { refl }")
        yield "open", src, [], None if bad else "checked"

    # A variable and a conflicting constructor stop the column test.
    # The remaining equation must refine the type of the dependent field.
    for depth, outer, flip, linear in product((1, 2, 3), (0, 1), (False, True), (False, True)):
        ix = succ(depth)
        wrap = lambda x: succ(outer, x)
        base = f"Box(index i:N,V(i)):D({wrap('i')});"
        other = f"Other:D({wrap('Z')});"
        decl = "type" if linear else "data"
        defs = V + f"{decl} D(n:N) {{ " + (other + base if flip else base + other) + " } "
        pat = "E"
        for i in reversed(range(depth)):
            pat = f"C(m{i},x{i},{pat})"
        for field in range(depth):
            src = defs + f"fn f(d:D({wrap(ix)})):N {{ match d {{ Box(i,{pat}) => x{field}; }} }}"
            val = f"Box({ix},{vec(list(range(1,depth+1)))})"
            yield "nested", src, ["f", val], succ(field+1)
        # Only the actual tail length can be returned.
        for change in (0, 1):
            src = defs + f"fn f(d:D({wrap(ix)})):V({succ(change)}) {{ match d {{ Box(i,{pat}) => E; }} }}"
            yield "tail", src, [], None if change else "checked"
        # The omitted case has the concrete witness Other.
        src = defs + f"fn f(d:D({wrap('Z')})):N {{ match d {{ Box(i,v) => {succ(depth)}; }} }}"
        yield "missing", src, [], None

    # Calls on the child have index m, independently of the result type.
    for depth, shift, law, arg in product(range(3), (0, 1), (False, True), ("n", "m", "S(m)", "S(n)", "Z")):
        k = lambda a: succ(depth, a)
        defs = f"data D(n:N) {{ A(index m:N):D({k('m')}); K(index m:N,D({k('m')})):D({k(succ(shift,'m'))}); }} "
        tag, ty, base = ("law", "Z==Z", "refl") if law else ("fn", "N", "Z")
        body = f"f({arg},r)"
        src = defs + f"{tag} f(index n:N,d:D({k('n')})):{ty} {{ match d {{ A(m) => {base}; K(m,r) => {body}; }} }}"
        valid = arg == "m" or (not shift and arg == "n")
        yield "law-index" if law else "fn-index", src, [], "checked" if valid else None

    # A live index stays a runtime value. The constructor equation still
    # establishes that passing it unchanged is right.
    for depth in range(3):
        i, j = succ(depth, "n"), succ(depth, "m")
        defs = f"data D(n:N) {{ A(index m:N):D({j}); K(index m:N,D({j})):D({j}); }} "
        src = defs + f"fn f(n:N,d:D({i})):N {{ match d {{ A(m) => n; K(m,r) => f(n,r); }} }}"
        yield "live", src, ["f", "S(Z)", "K(S(Z),A(S(Z)))"], "S(Z)"

    # Reopening the second match must preserve the indexed prefix.
    for law, rev, first, second in product((False, True), (False, True), ("m", "S(m)"), ("m", "S(m)", "n")):
        def args(n, x, b):
            return ",".join([b,n,x] if rev else [n,x,b])
        tag, ty, base = ("law", "Z==Z", "refl") if law else ("fn", "N", "Z")
        params = args("index n:N", "x:V(n)", "b:N")
        call = args(first, "r", "S(Z)")
        keep = args(second, "C(m,y,r)", "k")
        src = V + f"{tag} f({params}):{ty} {{ match x {{ E => {base}; C(m,y,r) => match b {{ Z => f({call}); S(k) => f({keep}); }}; }} }}"
        valid = first == "m" and second != "m"
        yield "lex-law" if law else "lex-fn", src, [], "checked" if valid else None

    # Recursive results used inside a match with an equation in its motive.
    for mutual, depth, inc, bad in product((False, True), range(3), (1, 2), (False, True)):
        ix = succ(depth)
        other = "S(Z)" if not depth else "Z"
        defs = V + f"data D(n:N) {{ Box(index i:N,V(i)):D(i); Other:D({other}); }} "
        pat = "E"
        for i in reversed(range(depth)):
            pat = f"C(m{i},x{i},{pat})"
        branch = "E" if bad else "Z"
        def fn(name, mate):
            step = succ(inc, f"{mate}(j,d)")
            return (f"fn {name}(a:N,d:D({ix})):N {{ match a {{ Z => {branch}; S(j) => "
                    f"match d {{ Box(i,{pat}) => {step}; }}; }} }} ")
        src = defs + fn("f","g" if mutual else "f") + (fn("g","f") if mutual else "")
        val = f"Box({ix},{vec([1]*depth)})"
        yield "mutual" if mutual else "recursive", src, ["f", succ(3), val], None if bad else succ(3*inc)

    # A child with unknown index must not block the test on the parent.
    for depth, other, bad in product((1, 2, 3), (False, True), (False, True)):
        extra = "X(W(S(Z))):W(Z);" if other else ""
        branch = "X(u) => f(Z,u);" if bad else "X(u) => Z;"
        call = "f(Z,u)" if other or not bad else "f(S(Z),u)"
        src = ("data W(n:N) { A(N):W(Z); B(W(Z)):W(Z); " + extra +
               "D(index m:N,W(m)):W(S(m)); } fn f(n:N,w:W(n)):N { match n { "
               f"Z => match w {{ A(k) => k; B(u) => S({call}); {branch if other else ''} }}; "
               f"S(j) => match w {{ D(m,u) => {succ(depth)}; }}; }} }}")
        yield "routes", src, ["f", "Z", "B(" * depth + "A(Z)" + ")" * depth], None if bad else succ(depth)

    # The proof uses an induction hypothesis inside the equation motive.
    # A(i) is usable only after i is refined. Bad has a different index.
    for depth, arg, false_goal in product(range(3), ("d", "A(i)", "Bad", "literal"), (False, True)):
        ix = succ(depth)
        other = "Z" if depth else "S(Z)"
        actual = f"A({ix})" if arg == "literal" else arg
        rhs = "S(a)" if false_goal else "a"
        src = (f"data D(i:N) {{ A(index i:N):D(i); Bad:D({other}); }} "
               "fn count(a:N):N { match a { Z => Z; S(j) => S(count(j)); } } "
               f"law id(a:N,d:D({ix})):count(a)=={rhs} {{ match a {{ Z => refl; S(j) => "
               f"match d {{ A(i) => rewrite id(j,{actual}); refl; }}; }} }}")
        yield "equation", src, [], None if false_goal or arg == "Bad" else "checked"


def run(exe, path, args):
    r = subprocess.run([exe, path], capture_output=True, text=True, timeout=60)
    assert r.returncode in (0, 1), r
    if not r.returncode and args:
        r = subprocess.run([exe, *(["run"] if exe == MAIN else []), path, "--", *args], capture_output=True, text=True, timeout=60)
        assert r.returncode == 0, (path, args, r.stderr)
    return (r.stdout.strip() if not r.returncode else None), r.stderr.strip()


def main():
    totals, failed = Counter(), 0
    with tempfile.TemporaryDirectory(dir=".lake") as tmp:
        folder = Path(".lake/merge-cases" if "--dump" in sys.argv else tmp)
        folder.mkdir(exist_ok=True)
        for i, (family, body, args, expected) in enumerate(cases()):
            path = folder / f"{i}-{family}.yuta"
            path.write_text("Spec M { data N { Z; S(N); } " + body + " }")
            old, _ = run(MAIN, path, args)
            new, why = run(MERGED, path, args)
            totals[family, old is not None, new is not None] += 1
            if new != expected or (old is not None and new is not None and old != new):
                print(i, family, args, "expected", expected, "got", new, "main", old, why[:240], body)
                failed += 1
    for key, count in sorted(totals.items()):
        print(key, count)
    print(sum(totals.values()), "cases,", failed, "unexpected")
    return int(failed != 0)


if __name__ == "__main__":
    sys.exit(main())
