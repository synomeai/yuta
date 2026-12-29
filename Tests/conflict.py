"""Specs that contradict themselves, and Specs that only look like it.

Each case says which laws are to blame, or that nothing should be said. The
random Specs of `search.py` are decided there by listing every implementation."""
import itertools
import pathlib
import re
import sys
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from search import HERE, yuta  # noqa: E402

N = "data N { Z; S(N); } data B { T; F; } "
QUEUE = ("data P { A; C; } data Ps { None; First(P, Ps); } data State; data Taken { Miss; Read(State, P); } "
         "fn init: State; fn put(s: State, x: P): State; fn take(s: State): Taken; data Holds(s: State, xs: Ps); "
         "fn cat(xs: Ps, ys: Ps): Ps { match xs { None => ys; First(x, r) => First(x, cat(r, ys)); } } "
         "law starts: Holds(init, None); "
         "law puts(s: State, xs: Ps, x: P, h: Holds(s, xs)): Holds(put(s, x), cat(xs, First(x, None))); "
         "law reads(s: State, xs: Ps, x: P, h: Holds(s, First(x, xs))): (t: State, take(s) == Read(t, x), Holds(t, xs)); ")
LE = "fn le(a: N, b: N): B { match a { Z => T; S(m) => match b { Z => F; S(k) => le(m, k); }; } } "
HALF = ("fn even(x: N): B; fn dbl(x: N): N; law dz: dbl(Z) == Z; law ds(x: N): dbl(S(x)) == S(S(dbl(x))); "
        "law ez: even(Z) == T; law es(x: N): even(S(S(x))) == even(x); ")

# kind, name, body of the Spec, the laws to blame
CASES = [
    ("one law", "constructors", N + "law bad: Z == S(Z); law fine: S(Z) == S(Z);", "bad"),
    ("one law", "every x", N + "law same(x: N, y: N): x == y;", "same"),
    ("one law", "grows", N + "fn f(x: N): N; law grows(x: N): f(x) == S(f(x));", "grows"),
    ("one law", "no root", N + "fn f(x: B): B; fn not(b: B): B { match b { T => F; F => T; } } law root(x: B): f(f(x)) == not(x);", "root"),
    ("two laws", "two values", N + "fn f(x: N): N; law fine: f(S(Z)) == Z; law a: f(Z) == Z; law b: f(Z) == S(Z);", "a b"),
    ("two laws", "two rules", N + "fn f(x: N): N; law keeps(x: N): f(x) == x; law zero(x: N): f(x) == Z;", "keeps zero"),
    ("two laws", "overlap", N + LE + "fn pick(a: N, b: N): N; law left(a: N, b: N, h: le(a, b) == T): pick(a, b) == a; "
     "law right(a: N, b: N, h: le(b, a) == T): pick(a, b) == S(b);", "left right"),
    ("two laws", "forgets", "data P { A; C; } data R { End; Held(R, P); } type State; fn start: State; fn put(s: State, x: P): State; fn close(s: State): R; "
     "law starts: close(start) == End; law puts(once s: State, index x: P): close(put(s, x)) == Held(close(s), x); "
     "law forget(once s: State, index x: P): close(put(s, x)) == close(s);", "puts forget"),
    ("two laws", "types", N + "data L[T] { Nil; Cons(T, L[T]); } fn rev[T](xs: L[T]): L[T]; fn one: L[N]; law keep[T](xs: L[T]): rev(xs) == xs; "
     "law nil: rev(Cons(Z, Nil)) == one; law o: one == Nil;", "keep nil o"),
    ("steps", "round trip", "data P { A; C; D; } fn f(x: P): P; law ac: f(A) == C; law cd: f(C) == D; law da: f(D) == A; law twice(x: P): f(f(x)) == x;", None),
    ("steps", "newest or oldest", QUEUE + "law stack(s: State, x: P): (t: State, take(put(s, x)) == Read(t, x));", "starts puts reads stack"),
    ("steps", "evidence", "data Op { Take; Back; } data Free { Both; None; } data Reply { Got; Busy; } data State; fn start: State; fn free(s: State): Free; fn reply(s: State, o: Op): Reply; "
     "data Allowed(o: Op, b: Free, r: Reply) { X: Allowed(Take, Both, Got); Y: Allowed(Take, None, Busy); W(b: Free): Allowed(Back, b, Got); } "
     "law fresh: free(start) == Both; law allowed(s: State, o: Op): Allowed(o, free(s), reply(s, o)); law busy(s: State): reply(s, Take) == Busy;", "fresh allowed busy"),
    ("induction", "part of itself", "data P { A; C; } data L { E; Cons(P, L); } fn f(x: L): L; fn g(x: L): L; law one(x: L): f(x) == Cons(A, g(x)); law two(x: L): g(x) == f(x);", "one two"),
    ("induction", "odd double", N + HALF + "fn top: N; law odd: even(dbl(top)) == F;", "dz ds ez es odd"),
    # Contradictions that are not found: the lemma speaks of two values, or is no equation with a fixed value.
    ("not found", "odd is even", N + HALF + "fn m: N; fn n: N; law meet: dbl(m) == S(dbl(n));", ""),
    ("not found", "descends", N + LE + "fn f(x: N): N; law down(x: N): le(S(f(S(x))), f(x)) == T;", ""),
    # No contradiction, though nothing or almost nothing fills them.
    ("consistent", "maybe no state", N + "data State; law odd(s: State): Z == S(Z);", ""),
    ("consistent", "copied", "type R; type Two { Two(R, R); } fn dup(x: R): Two; fn drop(x: R): R;", ""),
    ("consistent", "queue", QUEUE, ""),
    ("consistent", "halves", N + HALF + "fn top: N; law fine: even(dbl(top)) == T;", ""),
]

# A law added to, or changed in, a Spec of `Examples`.
CHANGED = [
    ("Bounded", "room: less(size(xs), n) == No)", "room: less(n, S(size(xs))) == No)", "starts saves refuses"),
    ("Loans", "  law starts:", "  law keeps(d: Desk, e: Desk, b: Book, m: Member, r: lend(d, b, m) == Lent(e)): holder(e, b) == holder(d, b);\n  law starts:", "keeps starts opens lends"),
    ("Policy", "  law allowed", "  law fair(s: State): reply(s, Take) == Got0;\n  law all(f: Free): (s: State, free(s) == f);\n  law allowed", "fair all allowed"),
    ("Sort", "  law rights", "  law still(r: Row): middle(r) == r;\n  law rights", "middles still"),
    ("Queue", "  law starts", "  law small(s: State): (r: Rest, (p: Page, close(s) == Held(r, p)));\n  law starts", "small starts"),
]


def blamed(out):
    m = re.search(r"contradiction: nothing can satisfy (.*?)(?: together)?\n", out)
    return {x.split(".")[-1] for x in m[1].split(", ")} if m else set()


def laws_out(text, laws):
    for l in laws:
        text = re.sub(r"law %s\b.*?;(?=\s*(law|fn|data|type|//|\}))" % l, "", text, count=1, flags=re.S)
    return text


def case(job):
    kind, name, text, want = job
    code, out = yuta("fill", "$0", texts=[text])
    got = blamed(out)
    if want is None:
        assert got, (name, out)
    else:
        assert got == set(want.split()), (name, want, out)
    if got:
        assert code == 1, (name, out)
        # The proof that was printed passes as a file.
        proof = out[out.index("Spec Refutation"):]
        again = yuta("$0", "$1", texts=[text, proof])[1]
        assert again.startswith("checked, open:"), (name, again)
        # None of these laws can be left out.
        for l in got:
            reduced = laws_out(text, [l])
            status, rest = yuta("fill", "$0", texts=[reduced])
            if (name, l) in {("Loans", "lends"), ("evidence", "allowed"), ("evidence", "busy")}:
                assert status == 0 and "Impl " in rest and "Proof " in rest, (name, l, rest)
                assert yuta("$0", "$1", texts=[reduced, rest]) == (0, "checked")
            assert not blamed(rest) or not blamed(rest) <= got, (name, l, rest)
    # Without `fill` it is a warning: the Spec is accepted either way.
    code, out = yuta("$0", texts=[text])
    quick = blamed(out)
    assert code == 0 and bool(quick) == ("\nwarning: contradiction" in out), (name, out)
    assert not quick or got, (name, "quick")
    return kind, name, got, bool(quick)


def check_example(job):
    _, name, text, _ = job
    dependencies = {"Array": [HERE / "Word/Word.yuta"]}
    return yuta(*dependencies.get(name, []), "$0", texts=[text])[1]


def main():
    jobs = [(k, n, f"Spec S {{ {t} }}\n", w) for k, n, t, w in CASES]
    for d, a, b, w in CHANGED:
        text = (HERE / d / "Spec.yuta").read_text()
        assert a in text, d
        jobs.append(("examples", d, text.replace(a, b, 1), w))
    for f in sorted(HERE.glob("*/Spec.yuta")):
        if f.parent.name not in ("Parser", "Codegen"):
            # With the files beside it that it uses.
            text = f.read_text()
            used = [f.with_name(m + ".yuta") for m in re.findall(r"\buse (\w+);", text)]
            text = "\n".join([g.read_text() for g in used if g.exists()] + [text])
            jobs.append(("as they are", f.parent.name, text, ""))
    fast = [j for j in jobs if j[0] != "as they are"]
    with ThreadPoolExecutor(4) as pool:
        rows = list(pool.map(case, fast))
        # The Specs of the examples are met by their parts, so nothing may be said.
        for (_, name, _, _), out in zip(jobs[len(fast):], pool.map(check_example, jobs[len(fast):])):
            assert out.startswith("checked, open:") and not blamed(out), (name, out)
    if "-v" in sys.argv:
        for kind, name, got, quick in rows:
            print(f"{kind:12} {name:18} {'at once' if quick else 'fill' if got else '-':8} {' '.join(sorted(got))}")
    for kind, group in itertools.groupby(rows, key=lambda r: r[0]):
        group = list(group)
        print(f"{kind}: {sum(bool(r[2]) for r in group)} of {len(group)} contradictions shown", end="; ")
    print(f"{len(jobs) - len(fast)} Specs of the examples: nothing said")


if __name__ == "__main__":
    main()
