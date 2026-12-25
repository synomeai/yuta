"""B6.2 library feasibility. Only fixtures and a public-facing law wrapper are generated."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from shutil import copytree

root = Path(__file__).resolve().parents[1]
ex = root / "Examples/B62Lib"
cli = root / ".lake/build/bin/yuta-old"


def check(*args, want=None, reject=None, status=0):
    p = run([cli, *args], text=True, capture_output=True, timeout=30)
    assert p.returncode == status, p
    if want:
        assert p.stdout.strip() == want, p
    if reject:
        assert reject in p.stderr + p.stdout, p


for name, values, expected in [
        ("demo", "1 0 2 3", "(3, (2, (1, 0)))"),
        ("dependent", "1 0 2 3", "((1, 2), (3, 0))"),
        ("fold", "1 2 3", "(2, (3, 1))"),
        ("Accepted", "1 2", "(1, 2)"),
        ("Refused", "1 2", "(2, 1)")]:
    check("run", ex / (name + ".yutap"), *values.split(), want=expected)

history = ex / "History.yuta"
src = history.read_text()
step = (root / "Examples/B61/Impl.yuta").read_text().split("{", 1)[1].rstrip()[:-1]
assert step in src
assert not any(x in src for x in ("Batch(", "thread(", "on("))
check("run", history, "retry", "Put(F0(A,B),C)",
      want="End(Full1(C, B), Saved(Read(Retried(Nil), A)))")
check("run", history, "run", "Get(Get(Get(Put(Get(Put(Put(Put(E0,A),B),C)),C))))",
      want="End(Empty1, Miss(Read(Read(Saved(Read(Refused(Saved(Saved(Nil)), C), A)), B), C)))")
check("run", history, "run", "Get(" * 256 + "E0" + ")" * 256,
      reject="constructor depth", status=1)

with TemporaryDirectory() as tmp:
    d = Path(tmp)
    bad = d / "bad.yuta"
    for old, new, diagnostic in [
        ("Put(End(q,h), x)", "Put(End(q,q), x)", "duplicate"),
        ("Put(End(q,h), x)", "Put(End(q,_), x)", "discard"),
        ("Put(End(q,h), x)", "Put(Put(q,h), x)", "unexpected pattern"),
        ("End(q, Saved(h))", "End(q, Nil)", "must be used once"),
        ("Read(h,x)", "Read(Read(h,x),x)", "must be used once"),
        ("Await(step(Push(q,x)), h)", "Await(step(Push(q,x)), q)", "incompatible"),
        ("End(Empty0, Nil)", "End(Empty0, xs)", "original input"),
        ("Await(Result,Log(Page))", "Await(Request,Log(Page))", "unexpected pattern"),
    ]:
        assert old in src
        bad.write_text(src.replace(old, new, 1))
        check("check", bad, reject=diagnostic, status=1)
    copytree(ex, d / "cases")
    f = d / "cases/Fold.yuta"
    f.write_text(f.read_text().replace("op(item,prev(X,op,z))", "op(item,op(item,prev(X,op,z)))"))
    check("check", d / "cases/fold.yutap", reject="mismatch", status=1)
    # Changing the stated equation too still cannot duplicate a linear command.
    f.write_text(f.read_text().replace("h:P(op(c,run(C,X,xs,op,z)))",
                                       "h:P(op(c,op(c,run(C,X,xs,op,z))))"))
    check("check", d / "cases/fold.yutap", reject="binder", status=1)

    # Expose only three small observation contexts, leaving the original
    # recursive implementations intact. These laws do not quantify over scripts.
    s, i = src.split("Impl Slots")
    s = s.split('  fn reuse step')[0]
    s += '''  inductive Trial(T) { Probe(T,T,T); }
  fn reuse keep(linear t: Trial(Page)): Acc;
  fn reuse left(linear t: Trial(Page)): Acc;
  fn reuse right(linear t: Trial(Page)): Acc;
  law busy : keep(Probe(a,b,x)) = End(Full0(a,b),Refused(Nil,x));
  law recovered : left(Probe(a,b,x)) = End(Full1(x,b),Saved(Read(Retried(Nil),a)));
  law wrap : right(Probe(a,b,x)) = End(Full0(a,x),Saved(Read(Retried(Nil),b)));
}
'''
    i = 'Impl Slots'+i
    i = i.replace('fn step(req)','fn reuse step(linear req: Request): Result').replace('fn run(xs)','fn reuse run(linear xs: Script(Page)): Acc').replace('fn retry(xs)','fn reuse retry(linear xs: Script(Page)): Acc')
    i = i.rstrip()[:-1]+'''
  fn keep(t) { case t { Probe(a,b,x) => run(Put(F0(a,b),x)); } }
  fn left(t) { case t { Probe(a,b,x) => retry(Put(F0(a,b),x)); } }
  fn right(t) { case t { Probe(a,b,x) => retry(Put(F1(a,b),x)); } }
}
'''
    a, b = d / "Spec.yuta", d / "Impl.yuta"
    a.write_text(s)
    b.write_text(i)
    check("verify", a, b, want="verified Spec.History Impl.Slots")
    b.write_text(i.replace("Saved(h)", "Miss(h)", 1))
    check("check", a, "--impl", b)
    check("verify", a, b, reject="recovered", status=1)

print("library: links, linearity, nested data, coverage, response laws and wrong tag checked")
