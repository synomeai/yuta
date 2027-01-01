"""Filling, comparing and exchanging, against answers found by listing every case.

Small random Specs and machines are decided here by brute force. The command may
say that it does not know. It may not accept or claim anything that is false."""
import itertools
import pathlib
import random
import re
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

ROOT = pathlib.Path(__file__).resolve().parent.parent
HERE = ROOT / "Examples"
BIN = ROOT / ".lake/build/bin/yuta"
EXCHANGEABLE = "exchangeable\nThe same remaining work gives the same answers if it type-checks in every version you move to."
BITS = "LH"


def example_spec(path):
    """Include the sibling Specs named by direct uses of this example."""
    text = path.read_text()
    used = [path.with_name(m + ".yuta") for m in re.findall(r"\buse (\w+);", text)]
    return "\n".join([f.read_text() for f in used if f.exists()] + [text])


def yuta(*args, texts=()):
    """Run the command; `$n` stands for a file with the n-th text."""
    with tempfile.TemporaryDirectory() as d:
        for i, t in enumerate(texts):
            (pathlib.Path(d) / f"{i}.yuta").write_text(t)
        args = [f"{d}/{a[1:]}.yuta" if str(a).startswith("$") else str(a) for a in args]
        p = subprocess.run([BIN, *args], capture_output=True, text=True, timeout=120)
    return p.returncode, (p.stdout + p.stderr).strip()


# Specs of two functions on bits. A model is a pair of tables.
MODELS = [(dict(zip(BITS, f)), dict(zip(BITS, g)))
          for f in itertools.product(BITS, repeat=2) for g in itertools.product(BITS, repeat=2)]
SIDES = ["L", "H", "x", "f(x)", "g(x)", "f(g(x))", "g(f(x))", "f(L)", "g(L)", "f(H)", "g(H)", "f(f(x))", "flip(x)", "flip(f(x))"]


def value(side, f, g, x):
    names = {"f": f.get, "g": g.get, "flip": dict(L="H", H="L").get, "L": "L", "H": "H", "x": x}
    return eval(side, {"__builtins__": {}}, names)


def random_laws(rng):
    return [tuple(rng.sample(SIDES, 2)) for _ in range(rng.randint(1, 3))]


def spec(laws):
    lines = "".join(f"  law l{i}(x: Bit): {a} == {b};\n" for i, (a, b) in enumerate(laws))
    return ("Spec S {\n  data Bit { L; H; }\n  fn f(x: Bit): Bit;\n  fn g(x: Bit): Bit;\n"
            "  fn flip(x: Bit): Bit { match x { L => H; H => L; } }\n" + lines + "}\n")


def allowed(laws):
    return {i for i, (f, g) in enumerate(MODELS)
            if all(value(a, f, g, x) == value(b, f, g, x) for a, b in laws for x in BITS)}


def compare_case(seed):
    rng = random.Random(seed)
    while True:
        a, b = random_laws(rng), random_laws(rng)
        if rng.random() < .5:
            b = a[:-1] + b[:1]
        # Laws that contradict each other imply everything; a few of those are enough.
        if allowed(a) and allowed(b) or rng.random() < .1:
            break
    code, out = yuta("compare", "$0", "--", "$1", texts=[spec(a), spec(b)])
    says = out.split("\n")[0].split(":")[0]
    x, y = allowed(a), allowed(b)
    truth = "equivalent" if x == y else "stronger" if x < y else "weaker" if x > y else "incomparable"
    assert says in (truth, "undecided"), (seed, a, b, truth, out)
    assert (code == 0) == (says != "undecided"), (seed, out)
    return "compare " + ("undecided" if says == "undecided" else truth)


def judged(laws, out):
    """Redundant laws can go together; a needed one cannot go after them."""
    name = lambda l: int(l.split(".l")[1])
    now = list(range(len(laws)))
    for l in re.findall(r"// redundant: (\S+)", out):
        now.remove(name(l))
    of = lambda ls: allowed([laws[i] for i in ls])
    assert of(now) == allowed(laws), (laws, out)
    for ls in re.findall(r"// needed.*?: (.*)", out):
        for l in ls.split(", "):
            assert of([i for i in now if i != name(l)]) != of(now), (laws, l, out)
    # Answers that the laws leave open, and those that they decide.
    able = lambda c, v: any(value(c, f, g, None) == v for i in allowed(laws) for f, g in [MODELS[i]])
    for c, v, w in re.findall(r"// not decided by the laws: (\S+) may be (\S+) or (\S+)", out):
        assert v != w and able(c, v) and able(c, w), (laws, c, out)
    for line in re.findall(r"// decided where tried: \S+: (.*)", out):
        for c, v in re.findall(r"(\S+) == (\w+)", line):
            assert able(c, v) and not any(able(c, w) for w in BITS if w != v), (laws, c, out)
    left = re.findall(r"// not known.*?: (.*)", out)
    return len(laws) - len(now), len(re.findall(r"S\.l\d", " ".join(left)))


def fill_case(seed):
    laws = random_laws(random.Random(seed))
    code, out = yuta("fill", "$0", texts=[spec(laws)])
    if code == 0:
        assert allowed(laws), (seed, laws, out)
        judged(laws, out)
        assert yuta("$0", "$1", texts=[spec(laws), out]) == (0, "checked"), (seed, laws, out)
        return "fill found"
    if out.startswith("contradiction"):
        # The laws it names contradict each other, and no fewer of them do.
        core = [laws[int(i)] for i in re.findall(r"S\.l(\d)", out.split("\n")[0])]
        assert code == 1 and not allowed(core) and all(allowed([l for l in core if l != k]) for k in set(core)), (seed, laws, out)
        return "fill contradiction"
    assert code == 1 and out.startswith("nothing found"), (seed, laws, out)
    return "fill missed" if allowed(laws) else "fill impossible"


# Machines with a hidden state, one input bit and one output bit.
MACHINE = """Spec M {
  data Bit { L; H; }
  data State;
  fn begin: State;
  fn step(s: State, x: Bit): State;
  fn out(s: State): Bit;
}
"""


def machine(name, m, apart):
    """`apart` puts the outputs into a Spec, so versions can differ there alone."""
    begin, step, out = m
    rows = " ".join(f"(S{s}, {x}) => S{t};" for (s, x), t in step.items())
    if apart:
        shows = " ".join(f"N{s} => {b};" for s, b in out.items())
        names = " ".join(f"S{s} => N{s};" for s in out)
        return (f"Spec Shows {{\n  use M;\n  data Name {{ {' '.join(f'N{s};' for s in out)} }}\n"
                f"  fn show(n: Name): Bit {{ match n {{ {shows} }} }}\n}}\n"
                f"Impl {name} : M {{\n  use Shows;\n  data State {{ {' '.join(f'S{s};' for s in out)} }}\n  fn begin {{ S{begin} }}\n"
                f"  fn step(s, x) {{ match (s, x) {{ {rows} }} }}\n"
                f"  fn out(s) {{ show(match s {{ {names} }}) }}\n}}\n")
    return (f"Impl {name} : M {{\n  data State {{ {' '.join(f'S{s};' for s in out)} }}\n  fn begin {{ S{begin} }}\n"
            f"  fn step(s, x) {{ match (s, x) {{ {rows} }} }}\n"
            f"  fn out(s) {{ match s {{ {' '.join(f'S{s} => {b};' for s, b in out.items())} }} }}\n}}\n")


def random_machine(rng):
    n = rng.randint(1, 3)
    return (rng.randrange(n), {(s, x): rng.randrange(n) for s in range(n) for x in BITS},
            {s: rng.choice(BITS) for s in range(n)})


def split_states(rng, m):
    """The same machine with a state doubled, so that an exchange exists."""
    begin, step, out = m
    n = len(out)
    old = rng.randrange(n)
    alias = lambda s: rng.choice([s, n]) if s == old else s
    step2 = {(s, x): alias(t) for (s, x), t in step.items()} | {(n, x): alias(step[old, x]) for x in BITS}
    return alias(begin), step2, out | {n: out[old]}


def exchange_case(seed):
    rng = random.Random(seed)
    one = random_machine(rng)
    kind = rng.random()
    if kind < .2:
        two = one[0], one[1], {s: rng.choice(BITS) for s in one[2]}
    else:
        two = split_states(rng, one) if kind < .8 else random_machine(rng)
    apart, other = rng.random() < .5, rng.choice("AB")
    move = {s: s if s in two[2] and rng.random() < .8 else rng.choice(list(two[2])) for s in one[2]}
    related = {(one[0], two[0]), *move.items()}
    while True:
        more = {(one[1][a, x], two[1][b, x]) for a, b in related for x in BITS} | related
        if more == related:
            break
        related = more
    # Sometimes a relation that is too small or too large.
    if rng.random() < .3:
        related ^= {(rng.choice(list(one[2])), rng.choice(list(two[2])))}
    valid = ((one[0], two[0]) in related and all(p in related for p in move.items())
             and all((one[1][a, x], two[1][b, x]) in related for a, b in related for x in BITS)
             and all(one[2][a] == two[2][b] for a, b in related))
    ctors = " ".join(f"P{a}{b}: SameState(S{a}, S{b});" for a, b in sorted(related))
    moved = (f"Impl Move : Exchange {{\n  use A; use {other}@2;\n  data SameState(a: State, b: State@2) {{ {ctors} }}\n"
             f"  fn moveState(s) {{ match s {{ {' '.join(f'S{a} => S{b};' for a, b in move.items())} }} }}\n}}\n")
    code, out = yuta("exchange", "$0", "$1", "--", "$0", "$2", "--", "$3",
                     texts=[MACHINE, machine("A", one, apart), machine(other, two, apart), moved])
    assert code == 0 or "exchangeable" not in out.splitlines(), (seed, out)
    if code == 0:
        assert valid, (seed, one, two, move, related, out)
        return "exchange accepted"
    assert "unfinished" in out, (seed, out)
    return "exchange missed" if valid else "exchange refused"


def refused(reason, *args, texts):
    code, out = yuta(*args, texts=texts)
    assert code == 1 and reason in out, (reason, args, texts[-1], out)


def swap(text, *pairs):
    for old, new in pairs:
        assert old in text, old
        text = text.replace(old, new, 1)
    return text


def pasted_cases():
    """A proof that `compare` found is accepted as it was shown."""
    spec = "Spec S { data B { L; H; } fn f(b: B): B; %s } "
    one, two = spec % "law r(b: B): f(b) == b;", spec % "law p(b: B): f(b) == f(b); law q: f(L) == L;"
    for more in ("", "Spec ShownS { }"):
        _, out = yuta("compare", "$0", "--", "$1", texts=[one + more, two])
        proof = out[out.index("Spec ", out.index("proved\n")):].split("\n}")[0] + "\n}"
        assert "proved\n" + proof in yuta("compare", "$0", "--", "$1", "--", "$2", texts=[one + more, two, proof])[1], (out, proof)


def offered_cases():
    """What a Spec offers with a body is compared like what it leaves open."""
    def version(offers, library=""):
        return ("Spec Box { data Bit { Off; On; } data State; fn start: State; fn tick(s: State): State; fn look(s: State): Bit; %s }\n"
                "Impl I : Box { data State { Cell; } fn start { Cell } fn tick(s) { s } fn look(s) { Off } }\n%s" % (offers, library))
    def laws(old, new):
        code, out = yuta("exchange", "$0", "--", "$1", texts=[old, new])
        assert code == 1, out
        return [l.split("law ")[1].split(":")[0].split("(")[0] for l in out.splitlines() if "  law " in l][4:] if out.startswith("Spec") else out
    see, g = "fn see(s: State): Bit { look(tick(s)) }", "fn g(s: State): Bit { %s } fn see(s: State): Bit { g(tick(s)) }"
    each = "fn each(s: State, k: State -> Bit): Bit { k(tick(s)) }"
    lib = "Spec L { use Box; data C { P; Q; } fn say(c: C): Bit { %s } fn both(s: State): Bit { say(P) } }"
    shared = "Spec W { data Bit { Off; On; } fn say(b: Bit): Bit { %s } }\n"
    over = lambda body: shared % body + version("use W; " + see.replace("look(tick(s))", "say(look(s))")).replace("data Bit { Off; On; } ", "")
    def indirect(body, ignored):
        return (shared % body + "Spec H { use W; fn call(b: Bit): Bit { say(b) } fn extra(b: Bit): Bit { %s } }\n" % ignored +
                version("use H; " + see.replace("look(tick(s))", "call(look(s))")).replace("data Bit { Off; On; } ", ""))
    for old, new, want in [
        # An indirect dependency matters. An unused declaration in the same import does not.
        (indirect("b", "b"), indirect("Off", "b"), ["see_same"]),
        (indirect("b", "b"), indirect("b", "Off"), []),
        # The same words about holes, whatever the variables are called.
        (version(see), version(see.replace("s: State", "z: State").replace("(s)", "(z)")), []),
        (version(each), version(each), []),
        # Another body. What only calls it needs nothing more.
        (version(see), version(see.replace("tick(s)", "s")), ["see_same"]),
        (version(g % "look(s)"), version(g % "look(tick(s))"), ["g_same"]),
        (version("fn say(b: Bit): Bit { b }"), version("fn say(b: Bit): Bit { Off }"), ["say_same"]),
        # The same words in the Spec, over a Spec that says something else.
        (over("b"), over("b"), []), (over("b"), over("Off"), ["see_same"]),
        (version(each), version(each.replace("tick(s)", "s")), ["each_same"]),
        (version(see), version(""), "the new version has no see with the same type"),
        (version(see), version("fn see(s: State, b: Bit): Bit { b }"), "the new version has no see with the same type"),
    ]:
        got = laws(old, new)
        assert got == want if isinstance(want, list) else want in got, (old, new, got)
    move = """Impl M : Exchange { data SameState(a: State, b: State@2) { All(a: State, b: State@2): SameState(a, b); } fn moveState(s) { start@2 } }
      Proof P : Exchange(M) { law movedState(s) { All(s, start@2) } law start_same { All(start, start@2) } law tick_same(s, t, h) { All(tick(s), tick@2(t)) }
        law look_same(s, t, h) { refl } }"""
    call = lambda old, new: yuta("exchange", "$0", "--", "$1", "--", "$2", texts=[old, new, move])
    off, on = version("fn see(s: State): Bit { Off }"), version("fn see(s: State): Bit { On }")
    code, out = call(off, on)
    assert code == 1 and "nothing fills Exchange.see_same" in out, out
    draft = move.replace("law look_same", "law see_same(s, t, h) { ?see } law look_same")
    code, out = yuta("exchange", "$0", "--", "$1", "--", "$2", texts=[off, on, draft])
    assert code == 1 and "Off == On" in out, out
    # Another way to the same answer is proved.
    told = move.replace("law look_same", "law see_same(s, t, h) { refl } law look_same")
    for new, code in [(version("fn see(s: State): Bit { look(s) }"), 0), (on, 1)]:
        assert yuta("exchange", "$0", "--", "$1", "--", "$2", texts=[off, new, told])[0] == code
    # A law cannot carry a value into an answer, so no exchange has to ask for it.
    leak = version("law pick: Bit%s fn see(s: State): Bit { pick }")
    for a, b in [(" { Off }", " { On }"), (";", ";")]:
        assert "see is a function, but it uses the law pick" in yuta("exchange", "$0", "--", "$1", texts=[leak % a, leak % b])[1]
    # A numeric constructor with a hidden field is not shared, even for identical sources.
    numbers = "N has numbers, so all that it is made of has to be the same in both versions"
    box = "Spec S { data T; data N { 0(T); 1; } fn f: N; } Impl I : S { data T { X; } fn f { 0(X) } }"
    named = "Spec S { data T; data N { 0(T); 1; } fn a: T; fn f: N { S.0(a) } fn g: N; }"
    for source in (box, named):
        refused(numbers, "exchange", "$0", "--", "$0", texts=[source])
    # The same public value prints as 1 * size(T) + 1. Only the hidden radix changes.
    digits = ("Spec S { data Bit { Off = 0; On = 1; } data T; data N { 0(Bit, T); } "
              "fn a: T; fn f: N { S.0(On, a) } } Impl I : S { data T { A = 0; B = 1; %s } fn a { B } }")
    versions = [digits % "", digits % "C = 2; D = 3;"]
    for source, answer in zip(versions, ["3", "5"]):
        assert yuta("$0", "--", "f", texts=[source]) == (0, answer)
    refused(numbers, "exchange", "$0", "--", "$1", texts=versions)
    # A type added only in the new version can still be matched by its qualified names.
    first = "Spec S { data T; } Impl I : S { data T { X; } }"
    taken = """Impl M : Exchange { use I; use I@2; data SameT(a: T, b: T@2) { All(a: T, b: T@2): SameT(a, b); } fn moveT(s) { match f@2 { S@2.0(x) => x; S@2.1 => I@2.X; } } }
      Proof P : Exchange(M) { law movedT(s) { All(s, I@2.X) } }"""
    assert yuta("exchange", "$0", "--", "$1", "--", "$2", texts=[first, box, taken]) == (0, EXCHANGEABLE)
    # A changed client outside the exchange interface is reported.
    assert call(version("", lib % "On"), version("", lib % "On")) == (0, EXCHANGEABLE)
    assert call(version("", lib % "On"), version("", lib % "Off")) == (
        0, EXCHANGEABLE + "\nnot compared, outside the exchange interface: L.say, L.both")


def rule_cases():
    """One rule makes the laws of an exchange, by the form of each type."""
    def version(spec, impl, proof=""):
        return "Spec P { data Bit { Off; On; } data X; %s }\nImpl I : P { data X { %s } %s }" % (spec, *impl) + (proof and f" Proof Q : P(I) {{ {proof} }}")
    def exchange(old, new, *move):
        texts = [old, new, *(["Impl M : Exchange { use I@2; %s fn moveX(s) { C } } Proof R : Exchange(M) { use I; use I@2; law movedX(s%s) { All(s, C) } %s }" % move] if move else [])]
        return yuta("exchange", "$0", "--", "$1", *(["--", "$2"] if move else []), texts=texts)
    every = "data SameX(a: X, b: X@2) { All(index a: X, index b: X@2): SameX(a, b); }"
    one, two = "A;", "C; D;"
    # What a law asks, and that it can be given: functions, type parameters, equations, pairs.
    for spec, fills, proof, law in [
        ("fn go(k: X -> X, x: X): Bit;", "fn go(k, x) { Off }", "law go_same(k, l, h, x, y, e) { refl }",
         "k_same: (index x: X, index x_new: X@2, SameX(x, x_new)) -> SameX(k(x), k_new(x_new))"),
        ("fn id[T](x: T): T;", "fn id[T](x) { x }", "law id_same[T, U, W](p, q, x) { (x, refl, refl) }",
         "(z: T_both, p(z) == id[T](p(x)), q(z) == id@2[T_new](q(x)))"),
        ("fn with[T](x: T, s: X): (T, X);", "fn with[T](x, s) { (x, s) }", "law with_same[T, U, W](p, q, x, s, t, h) { Both(p, q, x, s, t, h) }",
         "data SameX2[T, T_new, T_both](p: T_both -> T, q: T_both -> T_new, a: (T, X), b: (T_new, X@2))"),
        ("fn cut(s: X): (r: X, s == s); fn eq(s: X, t: X, e: s == t): Bit;", "fn cut(s) { (s, refl) } fn eq(s, t, e) { Off }",
         "law cut_same(s, t, h) { Both(s, t, s, t, refl, refl, h) } law eq_same(s, t, h, a, b, k, e, f) { refl }", "e: s == t, e_new: s_new == t_new)"),
        ("data N { Z; S(N); } data V[A](n: N) { E: V[A](Z); C(index n: N, a: A, v: V[A](n)): V[A](S(n)); } fn put(index n: N, x: X, v: V[X](n)): V[X](S(n));",
         "fn put(n, x, v) { P.C(n, x, v) }", "law put_same(n, x, y, h, v, w, k) { C(n, x, y, v, w, h, k) }", "data SameVX(n: N, n_new: N, a: V[X](n), b: V[X@2](n_new))"),
    ]:
        old, new = version(spec, (one, fills)), version(spec, (two, fills))
        code, out = exchange(old, new)
        assert code == 1 and law in out, (spec, out)
        assert exchange(old, new, every, "", proof) == (0, EXCHANGEABLE), (spec, exchange(old, new, every, "", proof))
    # The interface may grow, and what it had stays, wherever it is written.
    req = "data Req { %s } fn go(r: Req, s: X): X;"
    go, kept = "fn go(r, s) { s }", "law go_same(r, q, e, s, t, h) { h }"
    grown = version(req % "R; P; Q(Bit);", (two, go))
    assert exchange(version(req % "P; Q(Bit);", (one, go)), grown, every, "", kept) == (0, EXCHANGEABLE)
    # Every Spec says what the states of its own version are.
    holds = "data N { Z; S; } data Holds(s: X, m: N); data Other(s: X, t: X); fn new: X; law first: Holds(new, Z); law other(s: X): Other(s, s);"
    real = "data Holds(s: X, m: N) { H(s: X, m: N): Holds(s, m); } data Other(s: X, t: X) { O(s: X, t: X): Other(s, t); } fn new { %s }"
    old, new = (version(holds, (c, real % c[0]), "law first { H(%s, Z) } law other(s) { O(s, s) }" % c[0]) for c in (one, two))
    code, out = exchange(old, new)
    assert "law movedX(s: X, m: N, h: Holds(s, m)): SameX(s, moveX(s));" in out and "Other" not in out, out
    assert "law keeps_Holds_new(s: X, s_new: X@2, s_same: SameX(s, s_new)): (m: N, Holds@2(s_new, m));" in out, out
    assert exchange(old, new, every, ", m, h", "law keeps_Holds(s, t, h) { (Z, I.H(s, Z)) } law keeps_Holds_new(s, t, h) { (Z, I@2.H(t, Z)) } law new_same { All(new, new@2) }") == (0, EXCHANGEABLE)
    # Counterexamples to weaker rules. The same callback is used at two types, so equality at `T` is not enough.
    see = "fn see[T](k: X -> T, l: T -> X): Bit;"
    old, new = version(see, (one, "fn see[T](k, l) { Off }")), version(see, (two, "fn see[T](k, l) { match l(k(D)) { C => Off; D => On; } }"))
    code, out = exchange(old, new, every, "", "law see_same[T, U, W](p, q, k, m, km, l, n, ln) { refl }")
    assert code == 1 and "the two sides differ" in out, out
    # An operation or a constructor that goes takes its history with it, also on the way to a third version.
    new = "fn new: X;"
    fill = "fn new { %s }"
    less = "what the old version has may not go"
    numbers = "has numbers, so all that it is made of has to be the same in both versions"
    for one_, two_, reason in [
        (req % "P; Q(Bit);", req % "P;", less),
        (req % "P; Q(Bit);", req % "P; Q(Bit, Bit);", less),
        (new + " fn hot(s: X): X;", new, "the new version has no hot with the same type"),
        (new + " data D { P; Q; }", new, "the versions have different types D"),
        # A number would mean another value, whether or not a function takes it.
        (new + " data D { 0; 1; }", new + " data D { 1; 0; }", numbers),
        (new + " data D { P; 0; }", new + " data D { P; 0; R; }", numbers),
        (new + " data F { G; %s } data D { P(F, F) = 0; }" % "", new + " data F { G; %s } data D { P(F, F) = 0; }" % "K;", numbers),
        (new + " data D[T] { P(T, T) = 0; } fn see(d: D[X]): Bit;", None, numbers),
    ]:
        bodies = lambda spec, c: " ".join(b for name, b in [("fn new", fill % c), ("fn go", go), ("fn hot", "fn hot(s) { s }"), ("fn see", "fn see(d) { Off }")] if name in spec)
        two_ = two_ or one_
        refused(reason, "exchange", "$0", "--", "$1", texts=[version(one_, (one, bodies(one_, "A"))), version(two_, (two, bodies(two_, "C")))])


    # A type used only by a client is outside the exchange interface. If a number means another value there, that is said.
    own = lambda ctors: "Spec L { data D { %s } } " % ctors
    see, off = "fn see(s: X): Bit;", "fn see(s) { Off }"
    for ctors, note in [("1; 0;", "\nnot compared, outside the exchange interface: L.D"), ("0; 1;", "")]:
        assert exchange(own("0; 1;") + version(see, (one, off)), own(ctors) + version(see, (two, off)), every, "", "law see_same(s, t, h) { refl }") == (0, EXCHANGEABLE + note)

    # Move a live editor after erasing B. Undo needs the history as well as the screen.
    editor = ROOT / "labs/OneRule/move"
    spec = editor / "Spec.yuta"
    way = ["exchange", spec, editor / "Flat.yuta", "--", spec, editor / "Zipper.yuta", "--"]
    live = editor / "Live.yuta"
    move = editor / "Move.yuta"
    assert yuta(*way, move, live) == (0, EXCHANGEABLE)
    assert yuta(*way, move, live, "--", "undo1") == (0, "View(Then(Then(Start, A), B), End)")
    lost = swap(move.read_text(), ("load(split(Start, t, n), past(t, l))", "load(split(Start, t, n), None)"))
    refused("Zipper(b, a, None)", *way, "$0", live, texts=[lost])


def queue_cases():
    """A live queue moves from a chain to a tagged queue."""
    one, two = [HERE / f"Queue/{n}.yuta" for n in ("Spec", "Chain")], [HERE / f"Queue/{n}.yuta" for n in ("Spec", "Tagged")]
    way = ["exchange", *one, "--", *two]
    move = (HERE / "Queue/Move.yuta").read_text()
    assert yuta(*way, "--", "$0", texts=[move]) == (0, EXCHANGEABLE)
    assert yuta(*way, "--", "$0", "--", "live", "A", "B", "C", texts=[move]) == (0, "Held(Held(Held(End, A), B), C)")
    code, out = yuta(*way)
    assert code == 1 and "law close_same(once s: State, once s_new: State@2, s_same: SameState(s, s_new)): close(s) == close@2(s_new);" in out, out
    for reason, *pairs in [
        # A move that loses a page, turns two around, or starts afresh.
        ("the two sides differ", ("Front(o, l) => Busy(o, l);", "Front(o, l) => Busy(o, End);")),
        ("the two sides differ", ("Front(o, l) => Front(o, Held(l, x));", "Front(o, l) => Front(x, Held(l, o));")),
        ("", ("match s { Chain(r) => load(front(r)); }", "Idle")),
        # A relation that says too little, or that nothing satisfies.
        ("expected close(a) == close@2(b)", ("close(a) == close@2(b)): SameState(a, b)", "End == End): SameState(a, b)"),
         ("Seen(Chain(r), load(front(r)), same(r))", "Seen(Chain(r), load(front(r)), refl)"),
         ("{ rewrite puts(s, x); rewrite puts@2(t, x); rewrite close_same(s, t, h); refl }", "refl")),
        ("Seen", ("Seen(index a: State, index b: State@2, close(a) == close@2(b)): SameState(a, b);", "")),
        # Laws that stand on each other or on themselves.
        ("calls itself", ("match h { Seen(a, b, e) => e; }", "close_same(s, t, h)")),
        # Nothing else than the exchange may open both versions.
        ("not public", ("use Chain; use Tagged@2;", "use Tagged@2;")),
    ]:
        refused(reason, *way, "--", "$0", texts=[swap(move, *pairs)])
    # A program may already have names that end in a sign.
    marked = lambda path: path.read_text().replace("Rest", "Rest'").replace("close", "close'").replace("Tagged", "Chain'")
    texts = [*map(marked, (one[0], one[1], two[1])), marked(HERE / "Queue/Move.yuta")]
    call = ["exchange", "$0", "$1", "--", "$0", "$2", "--", "$3"]
    assert yuta(*call, texts=texts) == (0, EXCHANGEABLE)
    assert yuta(*call, "--", "live", "A", "B", "C", texts=texts) == (0, "Held(Held(Held(End, A), B), C)")
    assert yuta("compare", "$0", "--", "$0", texts=texts)[1].startswith("equivalent")
    # Only the names of a version have a number, and nothing new takes one.
    for text in ("Spec L@2 { }", "Spec L { data A@2 { B; } }", "Spec L { data A { B@2; } }", "Spec L { data A { B; } fn f@2: A { B } }",
                 "Spec L { data A { B; } fn f(x@2: A): A { B } }", "Spec L { data A { B; } fn f(x: A): A { let y@2 = x; B } }",
                 "Spec L { data A { B(A); C; } fn f(x: A): A { match x { B(y@2) => C; C => C; } } }", "Spec L { data A[T@2] { B; } }",
                 "Spec L { data A { B; } fn f(x: A) : A -> A { fn(y@2) { y@2 } } }"):
        refused("is a name of another version", "$0", texts=[text])
    # What a version leaves open is not filled by the move.
    chain = (HERE / "Queue/Chain.yuta").read_text()
    refused("fills Queue, which belongs to a version", "exchange", one[0], "--", *two, "--", "$0", texts=[chain + move])
    # A version that does not keep its own Spec is refused before any exchange.
    lossy = swap((HERE / "Queue/Tagged.yuta").read_text(), ("Busy(o, Held(later, x))", "Busy(o, later)"))
    refused("the two sides differ", "exchange", *one, "--", one[0], "$1", "--", "$0", texts=[move, lossy])


def spec_cases():
    """Specs over a hidden type, and proofs that the author gives."""
    text = (HERE / "Sort/Spec.yuta").read_text()
    first = swap(text, ("left(Quad(a, b, c, d)) == Quad(min(a, b), max(a, b), c, d)", "first(left(Quad(a, b, c, d))) == min(a, b)"),
                 ("  law lefts", "  fn first(r: Row): Bit { match r { Quad(a, b, c, d) => a; } }\n  law lefts"))
    proof = "Proof P : Cells@2 { law lefts@2(a, b, c, d) { %s } }"
    code, out = yuta("compare", "$0", "--", "$1", "--", "$2", texts=[text, first, proof % "rewrite lefts(a, b, c, d); refl"])
    assert "the second from the first: proved" in out, out
    refused("calls itself", "compare", "$0", "--", "$1", "--", "$2", texts=[text, first, proof % "lefts@2(a, b, c, d)"])
    refused("the two sides differ", "compare", "$0", "--", "$1", "--", "$2", texts=[text, first, proof % "refl"])
    # An Impl of the first Spec among the proofs would settle only its own case.
    hidden = "Spec S { data Bit { L; H; } type T; fn mk: T; fn f(index t: T): Bit; %s }"
    low = "Impl Low : S { type T { One; } fn mk { One } fn f(t) { L } } "
    for of in ("S@2", "S@2(Low)"):
        refused("must stay unknown", "compare", "$0", "--", "$1", "--", "$2",
                texts=[hidden % "", hidden % "law low(index t: T): f(t) == L;", low + "Proof P : %s { law low@2(t) { refl } }" % of])
    # The same words over a helper that means something else are another law.
    turned = swap(text, ("(High, High) => High; _ => Low;", "(Low, Low) => Low; _ => High;"))
    code, out = yuta("compare", "$0", "--", "$1", texts=[text, turned])
    assert code == 0 and out.startswith("incomparable"), out
    # What no law speaks of may differ all the same, and is named. What only
    # uses it, or writes it with other variables, is not.
    base = """Spec S { data B { F; T; } fn f(b: B): B; law l: f(F) == T; }
      Spec L { use S; fn say(b: B): B { match b { F => T; T => F; } } fn twice(b: B): B { say(say(b)) } }"""
    say = "fn say(b: B): B { match b { F => T; T => F; } }"
    for change, names in [(say, ""), ("fn say(c: B): B { match c { F => T; T => F; } }", ""),
                          ("fn say(b: B): B { b }", "L.say"), (say + " fn more: B { F }", "L.more")]:
        for pair in ([base, swap(base, (say, change))], [swap(base, (say, change)), base]):
            code, out = yuta("compare", "$0", "--", "$1", texts=pair)
            assert code == 0 and out.startswith("equivalent") and differing(out) == names, (change, out)
    # A hidden type: the given Impl decides that a law does not follow.
    queue, chain = (HERE / "Queue/Spec.yuta").read_text(), HERE / "Queue/Chain.yuta"
    other = swap(queue, ("== Held(close(s), x)", "== Held(End, x)"))
    code, out = yuta("compare", "$0", chain, "--", "$1", texts=[queue, other])
    assert "the second from the first: Queue.puts is false at s = Chain(Held(End, A)), x = A" in out, out


def differing(out):
    """What a comparison names as different besides laws."""
    line = [l for l in out.splitlines() if l.startswith("This compares laws")]
    assert len(line) == 1, out
    return line[0].partition("these differ: ")[2]


def joint_cases():
    """A reported input belongs to the original functions, even after rereading."""
    for extra, arg, call in [("", "", "g"), ("data T { K; }", "(y:T)", "g(K)")]:
        head = "Spec S { data B { A; Z; } " + extra + " fn g" + arg + ": B { %s } fn f(x:B):B; "
        left = head % "A" + "law keep: f(A) == A; }"
        right = head % "Z" + ("data U { K; } " if extra else "") + "law l(x:B): f(x) == x; }"
        impl = "Impl I : S { fn f(x) { " + call + " } } Proof H : S(I) { law keep { refl } }"
        texts = [left, impl, right]
        assert yuta("$0", "$1", texts=texts) == (0, "checked")
        for x in "AZ":
            assert yuta("$0", "$1", "--", "S.f", x, texts=texts) == (0, "A")
        for args, verdict in [(("$0", "$1", "--", "$2"), "weaker"), (("$2", "--", "$0", "$1"), "stronger")]:
            code, out = yuta("compare", *args, texts=texts)
            assert code == 0 and out.startswith(verdict) and "S.l is false at x = Z" in out, out
            assert "no Impl to try" in out and "is false at x = A" not in out, out

    # The difference is two references away, through a Spec.
    lib = ("Spec D { data B { A; Z; } fn first: B { %s } fn next:B { first } } "
           "Spec S { use D; fn f(x:B):B; ")
    texts = [lib % "A" + "}", "Impl I : S { fn f(x) { next } }", lib % "Z" + "law l(x:B): f(x) == x; }"]
    code, out = yuta("compare", "$0", "$1", "--", "$2", texts=texts)
    assert code == 0 and "is false at x = Z" in out and "no Impl to try" in out, out

    # Different names for the same definition. An empty Proof contributes no operation.
    same = "Spec D { data B { A; Z; } } Spec %s { use D; fn g:B { A } } Spec S { use %s; fn f:B; "
    texts = [same % ("L", "L") + "}", "Impl I : S { fn f { g } }",
             "Spec P { } " + same % ("R", "R") + "law l: f == Z; }", "Proof P : S(I) { }"]
    for files in [("$0", "$1"), ("$0", "$1", "$3")]:
        code, out = yuta("compare", *files, "--", "$2", texts=texts)
        assert code == 0 and "S.l is false for\nSpec" in out and "no Impl to try" not in out, out

    # An index-only term is legal inside the proof of a contradiction.
    head = ("Spec S { data B { A; Z; } data D(B) { W(x:B):D(x); } "
            "law pick(once x:B): B { A } ")
    texts = [head + "}", head + "law l(h:D(pick(A))): A == Z; }"]
    code, out = yuta("compare", "$0", "--", "$1", texts=texts)
    assert code == 0 and out.startswith("weaker") and "is false at h = W(pick(A))" in out, out
    assert "needed, some Impl of the others breaks it: S.l" in yuta("fill", "$1", texts=texts)[1]

    # A distinct pair separates the Specs, but no empty-match proof is available.
    head = "Spec S { data B { A; Z; } fn t:(B,B) { (A,A) } fn r:(B,B) { (A,Z) } "
    texts = [head + "}", head + "law l(x:B): t == r; }"]
    code, out = yuta("compare", "$0", "--", "$1", texts=texts)
    assert code == 0 and out.startswith("weaker") and "is false" not in out and "x =" not in out, out


def moved_cases(count=40):
    """An Impl of one version, put into the other. A model that is shown fits
    only one of them. Where one that fits is refused by the other although the
    laws follow, the difference that did it is named."""
    head = "Spec S { data T { A; B; } fn g: T { %s } fn f(x: T): T; %s }"
    rng, seen = random.Random(5), Counter()
    for n in range(count):
        laws = [[(x, rng.choice(["", "A", "B"])) for x in "AB"] for _ in range(2)]
        if n % 2:
            laws[1] = laws[0]
        says = [" ".join(f"law {x.lower()}: f({x}) == {v};" for x, v in row if v) for row in laws]
        gs = [rng.choice("AB") for _ in range(2)]
        specs = [head % (g, s) for g, s in zip(gs, says)]
        body = [rng.choice(["A", "B", "g", "g", "x"]) for _ in range(2)]
        impl = "Impl I : S { fn f(x) { match x { A => %s; B => %s; } } }" % tuple(body)
        proofs = ["Proof P : S(I) { %s }" % " ".join("law %s { refl }" % x.lower() for x, v in row if v) for row in laws]
        fits = [yuta("$0", "$1", "$2", texts=[s, impl, p])[0] == 0 for s, p in zip(specs, proofs)]
        if not fits[0]:
            continue
        code, out = yuta("compare", "$0", "$1", "$2", "--", "$3", texts=[specs[0], impl, proofs[0], specs[1]])
        first = out.split("the second from the first: ")[1]
        if first.startswith(("S.a is false", "S.b is false")):
            assert not fits[1], (specs, impl, out)
            seen["shown"] += 1
        elif first.startswith(("no other law", "proved")) and not fits[1]:
            assert differing(out) == "S.g", (specs, impl, out)
            seen["named"] += 1
    assert seen["shown"] and seen["named"], seen
    # The same words for another module: only the `use` line differs.
    both = ("Spec L { data U { C; D; } fn g: U { C } } Spec R { use L; fn g: U { D } } "
            "Spec S { use %s; fn f: L.U; law l: f == L.C; }")
    texts = [both % x for x in "LR"]
    code, out = yuta("compare", "$0", "--", "$1", texts=texts)
    assert code == 0 and "use L in S, use R in S" == differing(out), out
    # An Impl is no counterexample for the second Spec when its words name something else there.
    texts = ["Spec L { data T { A; B; C; } fn g: T { B } } Spec R { use L; fn g: T { C } } Spec S { use L; fn f: T; }",
             "Spec Q -> S { use L; } Spec I -> S(Q) { use Q; fn f { g } }"]
    texts.append(texts[0].replace("Spec S { use L; fn f: T; }", "Spec Q { use R; } Spec S { use L; fn f: T; law l: f == A; }"))
    code, out = yuta("compare", "$0", "$1", "--", "$2", texts=texts)
    assert "S.l is false" in out and "it is no Impl to try here" in out, out
    assert "Spec Q" in out and "use L;" in out, out
    # A constructor is what the type asked for makes of its name, and other types may use the name too.
    texts = ["Spec S { data T { A; B; } fn f: T; }", "Impl I : S { fn f { B } }", "Spec S { data T { A; B; } data U { B; } fn f: T; law l: f == A; }"]
    code, out = yuta("compare", "$0", "$1", "--", "$2", texts=texts)
    assert "S.l is false" in out and "no Impl to try" not in out, out
    # The same with a type and a function of the Impl itself.
    texts[1] = "Impl I : S { data W { B; C(T); } fn g(w: W): T { match w { B => A; C(t) => t; } } fn f { g(C(B)) } }"
    code, out = yuta("compare", "$0", "$1", "--", "$2", texts=texts)
    assert "S.l is false" in out and "no Impl to try" not in out, out
    # A type of the Impl that is made of another one there.
    texts = ["Spec L { data V { O; } } Spec R { data V { O; P; } } Spec S { data T { A; B; } fn f: T; }",
             "Spec Q -> S { use L; } Spec I -> S(Q) { use Q; data W { C(V); } fn g(w: W): T { match w { C(t) => B; } } fn f { B } }"]
    texts.append(texts[0].replace("Spec S", "Spec Q { use R; } Spec S").replace("fn f: T;", "fn f: T; law l: f == A;"))
    code, out = yuta("compare", "$0", "$1", "--", "$2", texts=texts)
    assert "S.l is false" in out and "it is no Impl to try here" in out, out
    # A hole in a body says nothing that could be compared.
    code, out = yuta("compare", "$0", "--", "$1", texts=["Spec S { data T { A; B; } law l: A == A { refl } }", "Spec S { data T { A; B; } law l: A == B { ?x } }"])
    assert code == 1 and out.startswith("unfinished"), out


# Specs that hide a type, and what is said about the answers of its operations.
HIDDEN = {
    "Bit": ("data State; fn new: State; fn set(s: State, b: Bit): State; fn get(s: State): Bit;"
            "law got(s: State, b: Bit): get(set(s, b)) == b; law over(s: State, b: Bit, c: Bit): set(set(s, b), c) == set(s, c);",
            "// not decided by the laws: get(new) may be L or H"),
    "Two": ("data Key { A; B; } data State; fn empty: State; fn add(s: State, k: Key): State; fn has(s: State, k: Key): Bit;"
            "law none(k: Key): has(empty, k) == L; law aa(s: State): has(add(s, A), A) == H; law ab(s: State): has(add(s, A), B) == has(s, B);"
            "law ba(s: State): has(add(s, B), A) == has(s, A); law bb(s: State): has(add(s, B), B) == H;",
            "// decided where tried: S.has: has(empty, A) == L, has(empty, B) == L, has(add(empty, A), A) == H, has(add(empty, A), B) == L"),
    "Stack": ("data State; data Pop { No; Yes(Bit, State); } fn empty: State; fn push(s: State, x: Bit): State; fn pop(s: State): Pop;"
              "law none: pop(empty) == No; law one(s: State, x: Bit): pop(push(s, x)) == Yes(x, s);",
              "// decided where tried: S.pop: pop(empty) == No, pop(push(empty, L)) == Yes(L, empty)"),
    "Same": ("data State; fn a(s: State): State; fn b(s: State): State; law ab(s: State): a(b(s)) == b(a(s));", ""),
    "Turn": ("data State; fn init: State; fn turn(s: State): State; fn get(s: State): Bit; law first: get(init) == L;"
             "law turned(s: State): get(turn(s)) == flip(get(s)); law twice(s: State): turn(turn(s)) == s;",
             "// decided where tried: S.get: get(init) == L, get(turn(init)) == H"),
    "Known": ("data State; data Ok(s: State); fn init: State; fn turn(s: State): State; fn get(s: State): Bit; law first: Ok(init);"
              "law keeps(s: State, h: Ok(s)): Ok(turn(s)); law turned(s: State, h: Ok(s)): get(turn(s)) == flip(get(s));",
              "// not decided by the laws: get(init) may be L or H"),
}


def hidden_cases():
    """The contents of a hidden type are guessed; the guess is checked as usual."""
    specs = {k: ("Spec S { data Bit { L; H; } fn flip(x: Bit): Bit { match x { L => H; H => L; } } " + s + " }", o) for k, (s, o) in HIDDEN.items()}
    specs["Queue"] = ((HERE / "Queue/Spec.yuta").read_text(), "// decided where tried: Queue.close: close(start) == End, close(put(start, A)) == Held(End, A)")
    # In these a law says what is seen of a state that an operation returns inside another type.
    specs |= {k: (example_spec(HERE / k / "Spec.yuta"), said) for k, said in
              (("Box", ""), ("Bounded", "=> Saved(State("), ("Loans", "// decided where tried: Loans.holder: holder(open, Novel) == Nobody"))}
    for name, (spec_, said) in specs.items():
        code, out = yuta("fill", "$0", texts=[spec_])
        assert code == 0 and said in out, (name, out)
        assert yuta("$0", "$1", texts=[spec_, out]) == (0, "checked"), (name, out)
    # A generated filler for an unrelated Spec must not hide M.C or
    # pollute the model search for the redundant law S.l.
    code, out = yuta("fill", "$0", texts=["Spec S { data B; } Spec M { data A { C; } law l: A { ?p } }"])
    assert code == 0 and "law l: A { C }" in out, out
    code, out = yuta("fill", "$0", texts=["Spec S { data B { T; } law l: T == T; } Spec M { use S; fn q: B { ?p } }"])
    assert code == 0 and "redundant: S.l" in out and "fn q: B { T }" in out, out
    # A Spec is proved from the laws alone, whatever fills them here.
    use = "Spec T { use Queue; law q: close(put(start, A)) == Held(End, A) { ?it } }"
    code, out = yuta("fill", "$0", "$1", texts=[specs["Queue"][0], use])
    assert code == 0 and "rewrite puts(start, A)" in out, out


def application_cases():
    """The constructor is private. Each application leaves one premise."""
    rules = """Spec Rules {
  data N { Z; S(N); }
  type Good(n: N);
  fn f(n: N): N;
  law sound(index n: N, h: Good(n)): f(n) == n;
  law step(index n: N, h: Good(n)): Good(S(n));
}
Impl Model : Rules {
  fn f(n) { n }
  type Good(n: N) { Ok(index n: N): Good(n); }
}
Proof Valid : Rules(Model) {
  law sound(n, h) { refl }
  law step(n, h) { Ok(S(n)) }
}
"""
    client = """Spec Client {
  use Rules;
  law twice(index n: N, h: Good(n)): Good(S(S(n))) { ?twice }
  law lift(index n: N, h: Good(n)): S(f(n)) == S(n) { ?proof }
}
"""
    code, out = yuta("fill", "$0", "$1", texts=[rules, client])
    assert code == 0 and "step(S(n), step(n, h))" in out, out
    assert "rewrite sound(n, h)" in out, out
    assert yuta("$0", "$1", texts=[rules, out]) == (0, "checked"), out
    # A law providing evidence of Good cannot implement an executable step.
    code, out = yuta("fill", "$0", "$1", texts=[rules, client.replace("law twice", "fn twice")])
    assert code == 1 and "nothing found" in out, out
    # Without the initial evidence the step law alone cannot start the chain.
    missing = "Spec Client { use Rules; law missing: Good(S(S(Z))) { ?proof } }"
    code, out = yuta("fill", "$0", "$1", texts=[rules, missing])
    assert code == 1 and "nothing found" in out, out


def implementation_cases():
    """The same application step builds data, public calls and certificates."""
    rules = """Spec Rules {
  data N { Z; S(N); }
  type Good(n: N);
  fn step(index n: N, h: Good(n)): Good(S(n));
  fn read(n: N): N;
  law same(n: N): read(n) == n;
}
Impl Model : Rules {
  type Good(n: N) { Ok(index n: N): Good(n); }
  fn step(n, h) { match h { Ok(k) => Ok(S(k)); } }
  fn read(n) { n }
}
Proof Valid : Rules(Model) {
  law same(n) { refl }
}
"""
    client = """Spec Client {
  use Rules;
  fn twice(index n: N, h: Good(n)): Good(S(S(n))) { ?body }
  fn certified(n: N): (m: N, m == read(n), m == n) { ?pair }
}
"""
    code, out = yuta("fill", "$0", "$1", texts=[rules, client])
    assert code == 0 and "step(S(n), step(n, h))" in out, out
    assert "(read(n), refl, same(n))" in out, out
    assert yuta("$0", "$1", texts=[rules, out]) == (0, "checked"), out

    assert yuta("$0", "$1", "--", "certified", "S(Z)", texts=[rules, out]) == (
        0, "(S(Z), (refl, refl))")

    # Composition through a public value must consume a linear input once.
    store = """Spec Store {
  data N { Z; S(N); }
  data Box { Put(N); }
  type A;
  type B;
  fn unpack(a: A): Box;
  fn pack(x: Box): B;
}
Impl StoreImpl : Store {
  type A { Old(Box); }
  type B { New(Box); }
  fn unpack(a) { match a { Old(x) => x; } }
  fn pack(x) { New(x) }
}
"""
    move = """Spec Client {
  use Store;
  fn move(a: A): B { ?move }
}
"""
    code, out = yuta("fill", "$0", "$1", texts=[store, move])
    assert code == 0 and "match unpack(a)" in out and "pack(Put(" in out, out
    assert yuta("$0", "$1", texts=[store, out]) == (0, "checked"), out

    # Indexed constructors, a deeper chain, and recursion on a smaller value.
    body = """Spec Copy {
  data N { Z; S(N); }
  data Good(n: N) { Start: Good(Z); Next(index n: N, Good(n)): Good(S(n)); }
  fn three(index n: N, h: Good(n)): Good(S(S(S(n)))) { ?body }
  data M { E; T(M); }
  fn copy(a: N): M { match a { Z => E; S(b) => T(?rest); } }
  law succ(a: N): copy(S(a)) == T(copy(a)) { refl }
}
"""
    code, out = yuta("fill", "$0", texts=[body])
    assert code == 0 and "Next(S(S(n)), Next(S(n), Next(n, h)))" in out, out
    assert "T(copy(b))" in out and yuta("$0", texts=[out]) == (0, "checked"), out


def proof_cases():
    """Proofs by induction that the search has to find, and a false law."""
    text = (HERE / "Laws.yuta").read_text()
    for name in ("append_assoc", "reverse_append", "reverse_twice", "flips_count", "le_refl"):
        at = text.index(f"  law {name}")
        body = text.index(" {\n", at)
        end = text.index("\n  }", body) + 4
        code, out = yuta("fill", "$0", texts=[text[:body] + " { ?it }" + text[end:]])
        assert code == 0 and yuta("$0", texts=[out]) == (0, "checked"), (name, out)
    # User holes must stay distinct from placeholders for the other laws.
    for hole in ("other_T_b", "h0_", "it_rest"):
        src = ("Spec T { data N { Z; } law a: (x: N) -> x == x { ?" + hole
               + " } law b: Z == Z { ?b } }")
        code, out = yuta("fill", "$0", texts=[src])
        assert code == 0 and yuta("$0", texts=[out]) == (0, "checked"), (hole, out)
    bad = "Spec T { data Bit { L; H; } data Bits { E; C(Bit, Bits); } law %s }"
    for law in ("all(a: Bit): a == L { ?it }", "eq(a: Bits, b: Bits): a == b { ?it }",
                "a1(x: Bit): x == L { a2(x) } law a2(x: Bit): x == L { ?it }"):
        code, out = yuta("fill", "$0", texts=[bad % law])
        assert code == 1, (law, out)


def main():
    queue_cases()
    offered_cases()
    rule_cases()
    pasted_cases()
    spec_cases()
    joint_cases()
    moved_cases()
    hidden_cases()
    application_cases()
    implementation_cases()
    proof_cases()
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    jobs = [(f, seed) for f in (compare_case, fill_case, exchange_case) for seed in range(count)]
    with ThreadPoolExecutor(4) as pool:
        seen = Counter(pool.map(lambda job: job[0](job[1]), jobs))
    for k, v in sorted(seen.items()):
        print(f"{k}: {v}")
    # The answers must not all be of the cautious kind.
    for k in () if count < 60 else ("compare equivalent", "compare stronger", "compare weaker", "compare incomparable",
              "fill found", "fill contradiction", "exchange accepted", "exchange refused"):
        assert seen[k], k


if __name__ == "__main__":
    main()
