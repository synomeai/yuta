"""UK-H8. A lending desk written only in .yuta: verify, exchange, compare with a model, reject broken desks."""
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent.parent
cli = root / ".lake/build/bin/yuta-old"
ex = root / "Examples/Lending"
spec = ex / "Spec.yuta"
slots, slips = ((ex / f"{n}.yuta", ex / f"{n}Proof.yuta") for n in ("Slots", "Slips"))


def call(*args, stdin=None):
    p = run([cli, *args], input=stdin, text=True, capture_output=True, timeout=120)
    return p.returncode, p.stdout.strip(), p.stderr


def accept(*args, **kw):
    code, out, err = call(*args, **kw)
    assert code == 0 and not err, (args, err[:300])
    return out


# Independent model: who holds each book, and the answer to every request.
def model(ops):
    held, log = {"Novel": None, "Atlas": None}, "Nil"
    for kind, book, who in ops:
        k = held[book]
        if kind == "Lend":
            log = f"Busy({log}, {who})" if k else f"Lent({log})"
            held[book] = k or who
        else:
            log = f"Back({log}, {k})" if k else f"Missing({log})"
            held[book] = None
    slot = lambda k: f"Held({k})" if k else "Free"
    return f"Closing({slot(held['Novel'])}, {slot(held['Atlas'])}, {log})"


def script(ops):
    s = "Open"
    for kind, book, who in ops:
        s = f"{kind}{book}({s},{who})" if who else f"{kind}{book}({s})"
    return s


steps = [("Lend", b, m) for b in ("Novel", "Atlas") for m in ("Ann", "Bob")] + \
    [("Return", b, None) for b in ("Novel", "Atlas")]
rows = [ops for n in range(4) for ops in product(steps, repeat=n)]

for impl, proof in (slots, slips):
    out = accept("verify", spec, impl, proof, "--batch", "run", stdin="".join(script(r) + "\n" for r in rows))
    assert out.splitlines() == [model(r) for r in rows], impl
print(f"Lending: two desks agree with the model on {len(rows)} histories")

for (a, pa), (b, pb) in ((slots, slips), (slips, slots)):
    assert accept("exchange", spec, a, b, "--proofs", pa, pb, "--run", "run",
                  "LendNovel(LendNovel(Open,Ann),Bob)") == "Closing(Held(Ann), Free, Busy(Lent(Nil), Bob))"
print("Lending: exchange in both directions with the same Spec")

busy = "Novel(Closing(Held(k),y,h),m) => Closing(Held(k),y,Busy(h,m));"
broken = [  # name, provider, old text, new text, whether the type check still passes
    ("hand over a lent book", slots, busy, "Novel(Closing(Held(k),y,h),m) => Closing(Held(m),y,Lent(Back(h,k)));", True),
    ("forget a return", slots, "Closing(Held(k),y,h) => Closing(Free,y,Back(h,k));",
     "Closing(Held(k),y,h) => Closing(Held(k),y,Missing(h));", True),
    ("lend twice", slips, "Wants(Found(s,k),h,m) => Counting(NovelSlip(s,k),Busy(h,m));",
     "Wants(Found(s,k),h,m) => Counting(NovelSlip(NovelSlip(s,k),m),Lent(h));", True),
    ("keep the slip", slips, "Counting(s,h) => tear(Brings(pullNovel(s),h));", "Counting(s,h) => Counting(s,Missing(h));", True),
    ("lose the borrower", slots, busy, "Novel(Closing(Held(k),y,h),m) => Closing(Held(m),y,Lent(h));", False),
]
with TemporaryDirectory() as tmp:
    bad = Path(tmp) / "Bad.yuta"
    for name, (impl, proof), old, new, typed in broken:
        text = impl.read_text()
        assert text.count(old) == 1, name
        bad.write_text(text.replace(old, new))
        assert (call("check", bad)[0] == 0) == typed, name
        code, out, _ = call("verify", spec, bad, proof, "run", "Open")
        assert code == 1 and not out, name
        code, out, _ = call("exchange", spec, *(slots[0], bad), "--proofs", slots[1], proof, "--run", "run", "Open")
        assert code == 1 and not out, name
        if typed:  # The change is a real violation, not only a failed proof.
            got = [accept("run", bad, "run", script(r)) for r in rows[:43]]
            assert got != [model(r) for r in rows[:43]], name
    # Same representation, different internal functions: the proof is untouched.
    text = slips[0].read_text().replace("pullNovel", "seek").replace("novelOverNovel", "top")
    text = text.replace("Counting(s,h) => tear(Brings(pullAtlas(s),h));", "Counting(s,h) => tidy(Brings(pullAtlas(s),h));")
    text = text.rstrip()[:-1] + "  fn reuse tidy(linear a: Give): Counter { case a { Brings(p,h) => tear(Brings(p,h)); } }\n}\n"
    bad.write_text(text)
    accept("verify", spec, bad, slips[1])
print(f"Lending: rejected {len(broken)} broken desks, kept the proof across an internal rewrite")

for name in ("Members", "Shelf"):
    accept("verify", *(ex / "Variants" / f"{name}{p}.yuta" for p in ("Spec", "Slots", "Proof")))
code, _, err = call("check", ex / "Failures/NaturalSlots.yuta")
assert code == 1 and "unknown type Script" in err
print("Lending: numbered members and an unbounded shelf pass, a history with two payload types does not")
