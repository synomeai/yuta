"""From repo root, run with python3 -B. Reproduce the five fixes and nearby cases."""
from pathlib import Path
from itertools import product
import sys, tempfile
old = Path("research/scripts/language-choice/review")
sys.path.insert(0, str(old))
from limit import run, tmp

work = tempfile.TemporaryDirectory(dir=tmp)
count = 0


def put(name, text):
    p = Path(work.name, name + ".yuta")
    p.write_text(text)
    return p


def call(*args, code=0, has=()):
    global count
    count += 1
    status, out = run(".lake/build/bin/yuta", *args)
    assert status == code and all(word in out for word in has), (args, status, out)
    return out


def five(f):
    return [(f,), ("run", f, "--", "f"), ("fill", f),
            ("compare", f, "--", f), ("exchange", f, "--", f)]


empty = put("Empty", "Spec S {}")
extra, cycle, ready, pending, body, orphan, draft, move = [
    old / (n + ".yuta") for n in "extra cycle ready pending body orphan draft move".split()]
call(extra, code=1, has=["unknown name bad"])
call("compare", empty, "--", empty, "--", extra, code=1, has=["unknown name bad"])
x = put("X", cycle.read_text().replace("Spec A", "Spec X"))
for f in [cycle, x]:
    assert call(f) == "checked"
    assert call("run", f, "--", "f") == "L"
no_y = put("NoY", x.read_text().split("Impl Y")[0])
assert call("run", no_y, "--", "f") == "L"
first = put("First", ready.read_text().splitlines()[0] + "\n")
goals = ["?p : S(I)", "nothing fills S.a", "⊢ f == f"]
for f in [first, ready]:
    call(f, code=1, has=goals)
call("run", ready, "--", "g", code=1, has=goals)
for f, words in [(pending, ["P: nothing fills S.b", "?p : S(I)", "nothing fills S.a", "nothing fills S.b"]),
                 (body, ["P: nothing fills S.b", "P.a: ?x"])]:
    for args in five(f):
        out = call(*args, code=1, has=words)
        if f == pending:
            assert out.count("nothing fills S.b") >= 2, out
impl = "Impl I : S { fn f { L } }"
notice = "Q was not checked because I was not given"
call(orphan, has=[notice, "checked, open"])
call(put("Given", orphan.read_text() + impl), code=1, has=["unknown name bad"])
call(draft, code=1, has=["unfinished"])
call("fill", draft, has=["ShownS"])
call("exchange", draft, "--", draft, "--", move, has=["exchangeable", "unfinished"])
print("originals", count)

for n in range(2, 5):
    for bits in product("AX", repeat=n):
        modules = []
        for i, pick in enumerate(bits):
            modules.extend([f"Spec {pick}{i} : S{i} {{ data B{i} {{ L{i}; H{i}; }} fn f{i}: B{i}; }}",
                            f"Impl A{i} : S{i} {{ fn f{i} {{ L{i} }} }}",
                            f"Impl X{i} : S{i} {{ use S{(i+1)%n}; fn f{i} {{ H{i} }} }}"])
        for order in [modules, modules[::-1]]:
            f = put("Ring", "\n".join(order))
            for args in [(f,), ("run", f, "--", "f0")]:
                if "A" not in bits:
                    call(*args, code=1, has=["circle"])
                else:
                    assert call(*args) == ("checked" if len(args)==1 else ("L0" if bits[0]=="A" else "H0"))
print("rings", count)

independent = ready.read_text().split("\n", 1)[1]
blocked = """Impl I : S { use U; fn f { L } }
Spec U { data D { A; } fn h: D; }
Impl X : U { fn h { A } }
Impl Y : U { fn h { A } }"""
call(put("Blocked", ready.read_text()+blocked), code=1, has=goals[:2]+["⊢ L == L"])
for src, needed in [(first, goals), (pending, ["?p : S(I)", "nothing fills S.a", "P: nothing fills S.b"]),
                    (body, ["P.a: ?x", "P: nothing fills S.b"])]:
    for addition in ["Spec U {}", independent, independent + "Impl K : T {}",
                     "Spec Z { data D { N; } law c: N == N; } Proof R : Z {}"]:
        other = put("Independent", addition)
        for files in [(src, other), (other, src)]:
            out = call(*files, code=1, has=needed)
            if src == pending:
                assert out.count("nothing fills S.b") >= 2, out
            if "Impl K" in addition:
                assert "K: nothing fills T.g" in out, out
            if "Proof R" in addition:
                assert "R: nothing fills Z.c" in out, out
print("inventory", count)

more = put("More", "Proof R : S(I) { law a { bad } }\nProof P : S(I) { law a { bad } }")
for files in [(orphan, more), (more, orphan), (orphan, more, put("J", independent))]:
    call(*files, has=[f"{k} was not checked because I was not given" for k in "QRP"])
    call(*files, put("Given", impl), code=1, has=["unknown name bad"])
print("deferred", count)

side = put("Side", "Spec S { data C { R; } fn f: C; } Impl J : S { fn f { R } }")
wide = put("Wide", "Spec S { data C { R; } fn g: C; }")
padding = put("Pad", "Library Pad {}")
proof = "Spec T { data B { L; H; } law a: L == L; } Proof P : T { law a { refl } }"
operation = "Spec T { data B { L; } fn h: B; } Impl K : T { fn h { L } }"
errors = [
    (extra.read_text(), "bad"),
    (proof.replace("L == L", "L == H"), "differ"),
    (operation.replace("h { L", "h { bad"), "bad"),
    (operation.replace("fn h:", "data D { N; } fn h:").replace("h { L", "h { N"), "not a constructor of B"),
    ("Library Lib { data B { L; } fn h: B { bad } }", "bad"),
    (proof.replace("Spec T", "Spec P : T") + " Proof Q : T { law a { bad } }", "bad"),
    (operation.replace("Spec T", "Spec K : T") + " Impl V : T { fn h { bad } }", "bad"),
]
for cmd, a, b, verdict in [("compare", empty, empty, "equivalent"),
                           ("compare", wide, empty, "stronger"), ("compare", empty, wide, "weaker"),
                           ("exchange", side, side, "exchangeable")]:
    prefix = [cmd, a, "--", b, "--"]
    pad = move if cmd == "exchange" else padding
    good = put("Good", proof)
    assert call(*prefix, pad, good).startswith(verdict)
    for text, reason in errors:
        bad = put("Bad", text)
        for files in [(pad, bad), (bad, pad)]:
            out = call(*prefix, *files, code=1, has=[reason])
            assert not any(v in out for v in ("equivalent", "stronger", "weaker", "incomparable", "exchangeable")), out
print("additional files", count)

# No verdict if a body is deferred in any input group.
z = put("Z", "Spec Z {}")
g = put("G", orphan.read_text().replace("f: B;", "f: B; fn g: B;"))
r = put("R", "Impl J : S { fn f { L } } Proof R : S(J) { law a { refl } }")
clean = put("Clean", orphan.read_text().split("Proof Q")[0])
for args in [
    ("compare", z, "--", z, "--", orphan),
    ("compare", orphan, "--", orphan),
    ("compare", orphan, "--", g),
    ("compare", g, "--", orphan),
    ("exchange", orphan, r, "--", orphan, r, "--", move),
    ("compare", clean, "--", orphan),
    ("compare", orphan, "--", clean),
    ("exchange", clean, r, "--", orphan, r, "--", move),
    ("exchange", orphan, r, "--", clean, r, "--", move),
    ("exchange", side, "--", side, "--", move, orphan),
]:
    out = call(*args, code=1, has=[notice])
    assert not any(v in out for v in ("equivalent", "stronger", "weaker", "incomparable", "exchangeable")), out
print(count, "calls")
