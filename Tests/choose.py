"""Choices are program-wide. Every implementation is checked in its own scope."""
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin"
QUEUE = ROOT / "Examples/Queue"


def call(*args, exe="yuta", code=0, says=None, mentions=()):
    p = subprocess.run([BIN / exe, *args], input="", capture_output=True, text=True, timeout=120)
    out = (p.stdout + p.stderr).strip()
    assert p.returncode == code, (args, p.returncode, out)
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

    spec, chain, tagged, client, move = (QUEUE / f"{k}.yuta" for k in ("Spec", "Chain", "Tagged", "Client", "Move"))
    queue = [spec, chain, tagged]
    a = put("A", "Library A { use Queue = Chain; }")
    b = put("B", "Library B { use Queue = Tagged; }")
    again = put("C", "Library C { use Queue = Chain; }")
    for files in (queue, queue[::-1]):
        call(*files, client)
        hint = ["Queue can be Chain or Tagged", "use Queue = Chain;"]
        for f in ("two", "Client.two", "Queue.start", "Tagged.under"):
            call("run", *files, client, "--", f, code=1, mentions=hint)
        call("run", *files, client, a, again, "--", "two", "A", "B", says="Held(Held(End, A), B)")
        call("run", *files, client, b, "--", "two", "A", "B", says="Held(Held(End, A), B)")
        call(*files, a, b, code=1, mentions=["A.yuta:1:17", "B.yuta:1:17", "one implementation of Queue"])
        call("run", *files, a, "--", "Tagged.under", "A", "End", code=1, mentions=["Queue is Chain"])
    call(spec, chain, a, says="checked")
    call(*queue, put("Leak", "Library Leak { use Queue = Chain; fn make: State { Chain(End) } }"),
         code=1, mentions=["not public"])
    for line, why in [("Queue = Absent", "was not given"), ("Chain = Tagged", "is not a Spec"),
                      ("Queue = A", "does not fill Queue")]:
        call(*queue, a, put("Bad", f"Library Bad {{ use {line}; }}"), code=1, mentions=[why])
    # The unchosen proof is still checked, even for run.
    wrong = put("Wrong", tagged.read_text().replace("Held(under(o, r), x)", "Held(under(x, r), o)"))
    call("run", spec, chain, wrong, a, "--", "start", code=1, mentions=["Wrong.yuta", "the two sides differ"])
    call(spec, chain, put("Half", tagged.read_text().split("Proof ByTagged")[0]), a,
         code=1, mentions=["Chain, ByChain: whole", "Tagged: leaves starts, puts open"])
    # Each side makes its own choice. The move sees exactly the two selected parts.
    call("exchange", *queue, a, "--", *queue, b, "--", move, "--", "live", "A", "B", "C",
         says="Held(Held(Held(End, A), B), C)")

    selected_move = put("Move", move.read_text().replace("use Exchange;", "use Exchange = Move;"))
    call("exchange", spec, chain, "--", spec, tagged, "--", selected_move, says="exchangeable")

    s = put("S", """Spec S { data B { L; H; } fn f: B; }
Impl I : S { fn f { L } }
Impl J : S { fn f { H } }""")
    i = put("I", "Library Left { use S = I; }")
    j = put("J", "Library Right { use S = J; }")
    t = put("T", """Spec T { use S; fn g: B; }
Impl K : T { use I; fn g { f } }
Impl M : T { use S = J; fn g { f } }""")
    k = put("K", "Library First { use T = K; fn go: B { g } }")
    m = put("M", "Library Last { use T = M; fn go: B { g } }")
    call(s, t, says="checked, open: S.f, T.g")
    call("run", s, t, "--", "f", code=1, mentions=["S can be I or J"])
    for select, value in ((k, "L"), (m, "H")):
        call("run", s, t, select, "--", "go", says=value)
        call("run", select, t, s, "--", "f", says=value)
    call(s, t, k, j, code=1, mentions=["T.yuta:2:", "J.yuta:1:", "one implementation of S"])
    call("compare", s, i, "--", s, j, mentions=["equivalent"])
    old = put("Old", "Spec X { data Bit { L; H; } fn x: Bit; law low: x == L; }")
    new = put("New", old.read_text().replace("low", "also"))
    proof = put("Proof", "Proof P : X@2 { law also@2 { low } } Library Pick { use X@2 = P; }")
    call("compare", old, "--", new, "--", proof, mentions=["the second from the first: proved"])
    draft = put("Draft", "Library Draft { use S = I; law same: f == f { ?it } }")
    call("fill", s, draft, mentions=["refl"])
    for cmd in (["fill", s], ["compare", s, "--", s, j], ["exchange", s, i, "--", s]):
        call(*cmd, code=1, mentions=["S can be I or J"])
    lone = put("Lone", s.read_text().split("Impl J")[0])
    # An unchosen implementation also needs the single implementation of a dependency.
    call(lone, put("Other", t.read_text().replace("S = J", "S = I")), k, says="checked")
    extra = put("Extra", "Library Extra { }")
    depends = put("Depends", s.read_text().replace("fn f { H }", "use Extra; fn f { H }"))
    call(depends, extra, t, k, says="checked")
    other = put("Independent", "Spec U { data C { A; } fn g: C; } Impl V : U { fn g { A } }")
    call("run", s, other, "--", "g", says="A")
    call("run", s, other, "--", "f", code=1, mentions=["S can be I or J"])
    call("0", a, t, m, exe="round-trip")

    # Tool is supplied by the host, which must take part in selection.
    tool = """Impl %s : Tool {
  data State { Done; }
  fn start(arg) { Done }
  fn turn(s) { Stop(%d) }
  fn next(s, a) { Done }
}"""
    tools = put("Tools", (tool % ("Zero", 0)) + "\n" + (tool % ("One", 1)))
    for name, code in (("Zero", 0), ("One", 1)):
        pick = put("Pick", f"Library Pick {{ use Tool = {name}; }}")
        call(tools, pick, exe="host", code=code, says="")

print("choosing implementations: passed")
