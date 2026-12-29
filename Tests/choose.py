"""Spec selections, dependent proof types and abstract clients."""
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
QUEUE = ROOT / "Examples/Queue"


def call(*args, exe="yuta", code=0, says=None, mentions=(), holes=""):
    p = subprocess.run([BIN / exe, *args], input="", capture_output=True, text=True, timeout=120)
    out = (p.stdout + p.stderr).strip()
    assert p.returncode == code, (args, p.returncode, out)
    if exe == "yuta" and code == 0 and isinstance(args[0], Path):
        expected = "checked" + (", open: " + holes if holes else "")
        assert p.stdout == expected + "\n", (args, expected, p.stdout)
    if says is not None:
        assert out == says, (out, says)
    for word in mentions:
        assert word in out, (word, out)
    return out


with tempfile.TemporaryDirectory() as tmp:
    def put(name, source):
        path = Path(tmp, name + ".yuta")
        path.write_text(source)
        return path

    # Even a verdict with no remaining obligations must read the extra files.
    empty = put("Empty", "Spec S {}")
    side = put("Side", "Spec S { data C { R; } fn g: C; } Impl J : S { fn g { R } }")
    for text in ["Spec T { data B { L; } law a: L == L; } Proof P : T { law a { bad } }",
                 "Spec T { data B { L; } fn f: B; } Impl I : T { fn f { bad } }"]:
        extra = put("Extra", text)
        for cmd, arg in [("compare", empty), ("exchange", side)]:
            call(cmd, arg, "--", arg, "--", extra, code=1, mentions=["unknown name bad"])

    # Imports of an interface cannot bring a selected rival into a candidate.
    ring = """Spec X : S { data B { L; } fn f: B; }
Impl X : S { use T; fn f { L } }
Spec D : T { data C { R; } fn g: C; }
Impl D : T { fn g { R } }
Impl Y : T { use S; fn g { R } }"""
    call("run", put("Ring", ring), "--", "f", says="L")
    call(put("Cycle", ring.replace("Spec D", "Spec Y")), code=1, mentions=["circle"])
    call(put("Broken", ring.replace("use S; fn g { R", "use S; fn g { bad")), code=1, mentions=["bad"])
    # An explicitly imported implementation is still concrete.
    direct = ring.replace("use S; fn g { R }", "use X; fn g { R } fn equal: f == L { refl }")
    call(put("Direct", direct))
    call(put("Opaque", direct.replace("use X;", "use S;")), code=1, mentions=["two sides differ"])

    draft = "Spec (I, ?p) : S { data B { L; } fn f: B; law a: f == f; }"
    independent = draft + " Spec T { data U { R; } fn g: U; } Impl J : T { fn g { R } }"
    call(put("Ready", independent), code=1, mentions=["?p : S(I)", "nothing fills S.a", "⊢ f == f"])
    given = draft + " Impl I : S { fn f { L } } Proof P : S(I) { law a { refl } }"
    pending = given.replace("law a:", "law b: L == L; law a:").replace("{ refl }", "{ ?x }")
    call(put("Pending", pending), code=1, mentions=["P: nothing fills S.b", "?x", "?p : S(I)", "S.a"])
    orphan = draft.replace("?p", "P") + " Proof Q : S(I) { law a { bad } }"
    q = put("Orphan", orphan)
    notice = "Q was not checked because I was not given"
    # 採用先がなく、仕様だけを検査する。
    call(q, mentions=[notice], holes="S.f, S.a")
    for cmd, clean in [("compare", empty), ("exchange", side)]:
        for args in [(q, "--", clean), (clean, "--", q), (clean, "--", clean, "--", q)]:
            out = call(cmd, *args, code=1, mentions=[notice])
            assert not any(v in out for v in ("equivalent", "stronger", "weaker", "incomparable", "exchangeable")), out
    call(put("Supplied", orphan + " Impl I : S { fn f { L } }"), code=1, mentions=["unknown name bad"])
    f = put("Draft", given)
    move = put("Move", "Proof E : Exchange { law f_same { refl } }")
    answer = call("exchange", f, "--", f, "--", move, mentions=["exchangeable"])
    assert answer.splitlines()[-1] == "adoption (I, ?p) for S is unfinished", answer

    spec, chain, tagged, client, move = (QUEUE / f"{k}.yuta" for k in ("Spec", "Chain", "Tagged", "Client", "Move"))
    def select(term):
        return put("Select" + str(len(list(Path(tmp).iterdir()))),
                   spec.read_text().replace("Spec Queue", f"Spec {term} : Queue"))

    a = select("(Chain, ByChain)")
    b = select("(Tagged, ByTagged)")
    # 候補が決まらないか、選んだ実装と証明の組が揃っていない。
    queue = "Queue.State, Queue.start, Queue.put, Queue.close, Queue.starts, Queue.puts"
    for files in ([chain, tagged], [tagged, chain]):
        call(spec, *files, client, holes=queue)
        call("run", spec, *files, client, "--", "two", "A", "B", code=1,
             mentions=["(Chain, ByChain)", "(Tagged, ByTagged)"])
        for picked in [a, b]:
            call("run", picked, *files, client, "--", "two", "A", "B", says="Held(Held(End, A), B)")
            call(picked, *files, put("Leak", "Spec Leak { use Queue; fn make: State { Chain(End) } }"),
                 code=1, mentions=["not public"])
    call(select("(Tagged, ByChain)"), chain, tagged, code=1,
         mentions=["type mismatch", "ByChain", "Queue(Chain)", "expected Queue(Tagged)"])
    call(select("(Chain, ?order)"), chain, tagged, code=1,
         mentions=["unfinished", "?order : Queue(Chain)", "Queue.starts", "Queue.puts", "⊢"])
    pending = call(select("(Chain, ?order)"), client, code=1,
                   mentions=["?order : Queue(Chain)", "Queue.starts", "Queue.puts"])
    assert "nothing fills Queue.start\n" not in pending, pending
    call(a, client, holes=queue)
    call(a, tagged, client, holes=queue)
    call("run", a, tagged, client, "--", "two", "A", "B", code=1, mentions=["Chain", "was not given"])
    half = put("Half", chain.read_text().split("Proof ByChain")[0])
    call(a, half, client, holes=queue)
    body = put("OnlyProof", "Proof ByChain" + chain.read_text().split("Proof ByChain")[1])
    call(a, body, client, holes=queue)
    call("compare", a, body, "--", spec, code=1, mentions=["ByChain was not checked because Chain was not given"])
    call(a, chain, put("JustTagged", tagged.read_text().split("Proof ByTagged")[0]), says="checked")
    call("run", a, half, client, "--", "two", "A", "B", code=1, mentions=["ByChain", "was not given"])
    call(spec, put("Old", "Proof P : Queue for Chain {}"), code=1, mentions=["expected '{' before 'for'"])
    call(spec, put("Override", "Spec L { use Queue = Chain; }"), code=1)
    wrong = put("Wrong", tagged.read_text().replace("Held(under(o, r), x)", "Held(under(x, r), o)"))
    call("run", a, chain, wrong, "--", "start", code=1, mentions=["Wrong.yuta", "the two sides differ"])
    wrong = put("Wrong", tagged.read_text().replace("law starts { refl }", "law starts { bad }"))
    call(a, chain, wrong, code=1, mentions=["bad"])
    # A second proof for the same implementation is another choice.
    other = put("Other", "Proof Again" + chain.read_text().split("Proof ByChain")[1])
    call(a, chain, other, says="checked")
    call(spec, chain, other, holes=queue)
    call("run", spec, chain, other, "--", "start", code=1, mentions=["(Chain, Again)", "(Chain, ByChain)"])
    call("0", a, chain, select("(Chain, ?order)"), exe="round-trip")
    # The very same input files, except for the header term.
    for command, args, code in [("compare", [], 0), ("exchange", [], 1)]:
        answers = [call(command, x, chain, tagged, "--", y, chain, tagged, *args, code=code)
                   for x, y in [(a, b), (b, a)]]
        assert answers[0] == answers[1], answers
    call("exchange", a, chain, "--", b, tagged, "--", move, "--", "live", "A", "B", "C",
         says="Held(Held(Held(End, A), B), C)")

    # One remaining obligation is a single term.
    source = """Spec S { data B { L; H; } fn f: B; }
Impl I : S { fn f { L } }
Impl J : S { fn f { H } }"""
    s = put("S", source)
    for name, answer in [("I", "L"), ("J", "H")]:
        selected = put("Chosen", source.replace("Spec S", f"Spec {name} : S"))
        call("run", selected, "--", "f", says=answer)
        draft = put("Draft", "Spec Request { use S; } Proof Draft : Request { use S; law same: f == f { ?it } }")
        call("fill", selected, draft, mentions=["refl"])
    law = put("Law", """Spec P : X { data D { D; } law l: D == D; }
Proof P : X { law l { refl } } Proof R : X { law l { refl } }""")
    call(law, says="checked")
    t = "Spec T { use S; fn g: B; } Impl K : T { fn g { f } }"
    # S の候補が二つあり、T の実装はどちらにも依存しない。
    call(s, put("Good", t), holes="S.f")
    call(s, put("Bad", t.replace("g { f", "g { bad")), code=1, mentions=["bad"])
    u = put("U", "Spec U { data C { A; } fn g: C; } Impl V : U { fn g { A } }")
    call("run", s, u, "--", "g", says="A")
    call("run", s, u, "--", "f", code=1, mentions=["S can be I or J"])
    # Tool is supplied by the host, which must take part in selection.
    tool = """Impl %s : Tool {
  data State { Done; }
  fn start(arg) { Done }
  fn turn(s) { Stop(%d) }
  fn next(s, a) { Done }
}"""
    tools = put("Tools", (tool % ("Zero", 0)) + "\n" + (tool % ("One", 1)))
    call(tools, exe="host", code=3, mentions=["Tool can be One or Zero"])
    call(put("Zero", tool % ("Zero", 0)), exe="host", says="")

print("choosing implementations: passed")
