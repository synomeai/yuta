"""A Spec that is filled by one Impl and one Proof can be filled by several that
hold the same declarations. For these programs the answer is the same, and so is
what runs. It need not be where a type argument is left out, or where a piece
declares a name that the Spec has with a body: a name follows the module that it
is written in. The pieces use each other for that reason."""
import pathlib
import random
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = pathlib.Path(__file__).resolve().parent.parent
BIN = ROOT / ".lake/build/bin/yuta"
HEAD = re.compile(r"(Spec|Impl|Proof|Library)\s+(\w+)\s*(?::\s*(\w+)\s*(?:for\s+(\w+)\s*)?)?\{")


def block(text, i):
    """The end of the block that opens at `i`."""
    depth = 0
    while True:
        if text.startswith("//", i):
            i = text.index("\n", i)
        depth += {"{": 1, "}": -1}.get(text[i], 0)
        i += 1
        if depth == 0:
            return i


def modules(text):
    text, i = re.sub(r"//[^\n]*", "", text), 0
    while m := HEAD.search(text, i):
        i = block(text, m.end() - 1)
        yield m[1], m[2], m[3], m[4], text[m.end():i - 1]


def items(body):
    out, i = [], 0
    for m in re.finditer(r"\b(use|data|type|fn|law)\b", body):
        if m.start() < i:
            continue
        # An item ends with `;`, or with the block after its type.
        j, depth = m.end(), 0
        while True:
            c = body[j]
            if c == "{" and depth == 0:
                j = block(body, j)
                break
            depth += {"(": 1, "[": 1, ")": -1, "]": -1}.get(c, 0)
            j += 1
            if c == ";" and depth == 0:
                break
        out.append((m[1], body[m.start():j]))
        i = j
    return out


def split(text, rng, count):
    out = []
    for role, name, of, via, body in modules(text):
        if of is None or re.search(rf"\b{name}\.", text):
            out.append(f"{role} {name}{f' : {of}' if of else ''}{f' for {via}' if via else ''} {{ {body} }}")
            continue
        its = items(body)
        uses = " ".join(t for k, t in its if k == "use")
        parts = [[] for _ in range(count)]
        for k, t in its:
            if k != "use":
                rng.choice(parts).append(t)
        names = [name] + [f"{name}Piece{i}" for i in range(1, count)]
        for n, part in zip(names, parts):
            others = " ".join(f"use {m};" for m in names if m != n)
            out.append(f"{role} {n} : {of}{f' for {via}' if via else ''} {{ {uses} {others} {' '.join(part)} }}")
    rng.shuffle(out)
    return "\n".join(out)


def call(text, *run):
    with tempfile.TemporaryDirectory() as d:
        path = pathlib.Path(d, "p.yuta")
        path.write_text(text)
        p = subprocess.run([BIN, *(["run", path, "--", *run] if run else [path])], capture_output=True, text=True, timeout=200)
        return p.returncode, (p.stdout + p.stderr).strip()


TYPES = """Spec S { data T { A; B; } data P[X] { Nil; Cons(X, P[X]); } %s fn f: F; fn g(x: F): G; fn see(x: G): T; law seen: see(g(f)) == B; }
Impl I : S { %s } Proof Q : S for I { law seen { refl } } Library L { use S; fn h: T { see(g(f)) } }"""
CASES = {
    "types": TYPES % ("data F; data G;", "data F { C(G); E; } data G { D(F); } fn f { C(D(E)) } fn g(x) { D(x) } fn see(x) { match x { D(y) => match y { E => A; C(z) => B; }; } }"),
    "resources": TYPES % ("type F; type G;", "type F { C(G); E; } type G { D(F); } fn f { C(D(E)) } fn g(x) { D(x) } fn see(x) { match x { D(y) => left(y); } } fn left(x: F): T { match x { E => B; C(z) => see(z); } }"),
    "three types": TYPES % ("data F; data G;", "data F { C(X); E; } data G { D(F); } data X { Y(G); } fn f { C(Y(D(E))) } fn g(x) { D(x) } fn see(x) { match x { D(y) => match y { E => A; C(z) => B; }; } }"),
    "under a type": TYPES % ("data F; data G;", "data F { C(P[G]); } data G { D(F); } fn f { C(Cons(D(C(Nil)), Nil)) } fn g(x) { D(x) } fn see(x) { match x { D(y) => match y { C(z) => match z { Nil => A; Cons(a, b) => B; }; }; } }"),
    "indices": TYPES % ("data V(x: T); data F; data G;", "data V(x: T) { U: V(A); } data F { C(V(A)); } data G { D(F, V(A)); } fn f { C(U) } fn g(x) { D(x, U) } fn see(x) { match x { D(y, z) => B; } }"),
    "a type about a function": TYPES % ("data F; data G; fn a: T; data V(x: T);", "data V(x: T) { U: V(B); } fn a { B } data F { C(V(a)); } data G { D(F); } fn f { C(U) } fn g(x) { D(x) } fn see(x) { a }"),
    "a circle of functions": TYPES % ("data F; data G; fn a: T; fn b: T;", "data F { C; } data G { D; } fn f { C } fn g(x) { D } fn a { b } fn b { a } fn see(x) { a }"),
    "a circle of laws": (TYPES % ("data F; data G; law no: A == B; law nor: A == B;", "data F { C; } data G { D; } fn f { C } fn g(x) { D } fn see(x) { B }")).replace("Library", "Proof R : S for I { law no { nor } law nor { no } } Library"),
    "indices in a circle": TYPES % ("data F; data G; data V(x: T); data W(x: T);", "data V(x: T) { U(W(A)): V(A); } data W(x: T) { K(V(A)): W(A); } data F { C; } data G { D; } fn f { C } fn g(x) { D } fn see(x) { B }"),
    "a type inside a function": TYPES % ("data F; data G;", "data F { C(G -> G); } data G { D(F); } fn f { C(fn(x) { x }) } fn g(x) { D(x) } fn see(x) { B }"),
}
CASES["fields and equations at types in a circle"] = """Spec S { data T { A; B; } data F; data G; fn f: F; fn g: G; fn see(x: F): T; law one: f == f; law two: g == g; }
Impl I : S { data F { C(G); E; } data G { D(F); } fn f { C(D(E)) } fn g { D(E) } fn see(x) { B } } Proof Q : S for I { law one { refl } law two { refl } }
Library L { use S; data P[X] { N; Z(X, P[X]); } data H { K(F, G, P[G], P[F]); }
  law a(x: F, y: G, p: x == f, q: y == g): (x, y) == (f, g) { rewrite p; rewrite q; refl }
  fn mk: H { K(f, g, Z(g, N), Z(f, N)) } fn t(h: H): T { match h { K(a, b, c, d) => see(a); } } fn h: T { t(mk) } }"""
REFUSED = [c for c in CASES if "a circle of" in c or "indices in" in c or "inside" in c]


def main():
    rng = random.Random(9)
    programs = dict(CASES)
    files = {p: list(modules(p.read_text())) for p in sorted((ROOT / "Examples").rglob("*.yuta"))}
    for p in files:
        group, missing = [p], True
        while missing:
            held = [m for q in group for m in files[q]]
            names = {m[1] for m in held}
            asked = {x for m in held for x in [m[2], m[3], *re.findall(r"\buse (\w+);", m[4])] if x}
            missing = sorted(asked - names)
            found = [q for q in files if missing and missing[0] in {m[1] for m in files[q]} and not names & {m[1] for m in files[q]}]
            if missing and not found:
                break
            group += sorted(found, key=lambda q: q.parent != p.parent)[:1]
        slow = {"Codegen", "Parser", "Lexer"} & {q.parent.name for q in group}
        if not missing and not slow and any(m[2] for q in group for m in files[q]):
            programs[str(p.relative_to(ROOT))] = "\n".join(q.read_text() for q in group)
    jobs = []
    for name, text in CASES.items():
        assert (call(text)[0] == 1) == (name in REFUSED), (name, call(text))
    for name, text in programs.items():
        if text:
            whole = call(text)
            for n in (2, 3) if name not in CASES else (2, 2, 2, 3, 3, 3):
                jobs.append((name, whole, split(text, rng, n)))
    def one(job):
        name, whole, text = job
        got = call(text)
        same = got[0] == whole[0] and (got == whole or got[0] == 1)
        if same and name in CASES and got[0] == 0:
            same = call(text, "L.h") == (0, "B")
        return same, name, whole, got, text
    bad = 0
    with ThreadPoolExecutor(4) as pool:
        for same, name, whole, got, text in pool.map(one, jobs):
            if not same:
                bad += 1
                print(name, whole, got, text, sep="\n")
    assert not bad
    print(f"pieces: {sum(j[1][0] == 0 for j in jobs)} accepted and {sum(j[1][0] != 0 for j in jobs)} refused of {len(jobs)} ways to write {len({j[0] for j in jobs})} programs, as before")


if __name__ == "__main__":
    main()
