"""Exercise automatic verification, typed diagnostics and strict explicit replay."""
import json
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin/yuta-old"
EX = ROOT / "Examples"


def suite(tmp):
    counts = [0]*4

    def check(*args, code=0, error=None):
        r = run([BIN, "verify", *args], text=True, capture_output=True, timeout=90)
        assert r.returncode == code, (r, code)
        counts[code] += 1
        if error is not None:
            assert error in r.stderr and not r.stdout, r
            return
        assert not r.stderr, r
        if not code:
            return r.stdout.strip()
        j = json.loads(r.stdout)
        assert j["status"] == ("pending" if code == 3 else "counterexample"), j
        assert j["residuals"]
        return j

    def save(name, text):
        p = tmp / (name+".yuta")
        p.write_text(text)
        return p

    # Same ten source pairs as the proof-generation study, directly via
    # the product CLI. No proof file is supplied, even for guarded laws.
    for a,b in [("B60/Spec","B60/Impl"), ("B60/Spec","B61/Impl"),
                ("B50/Spec","B50/Split"), ("B31/Cells/Spec","B31/Cells/Impl"),
                ("B43/Queue/Spec","B43/Queue/Preview/Impl"),
                ("B30/Format","B30/direct/Impl"), ("B30/Format","B30/rebuild/Impl"),
                *((f"Data/{k}/Spec",f"Data/{k}/Impl") for k in ("Nat","List","Tree"))]:
        assert check(EX/(a+".yuta"),EX/(b+".yuta")).startswith("verified Spec.")

    # Nontrivial helper calls. Both paths must execute the chosen implementation.
    for name, fn, x, y, old, bad in [
        ("List","swapFirst","Cons(On,Cons(Off,Nil))",
         "Cons(Off, Cons(On, Nil))","Cons(y, Cons(x, rest))","Cons(x, Cons(y, rest))"),
        ("Tree","rotateRight","Node(Node(Empty,On,Empty),Off,Node(Empty,On,Empty))",
         "Node(Empty, On, Node(Empty, Off, Node(Empty, On, Empty)))",
         "Node(right, mark, left)","Node(left, mark, right)")]:
        d = EX/"Data"/name
        impl = EX/"B61"/(name+".yuta")
        args = [d/"Spec.yuta",impl]
        assert check(*args,"--run",fn,x)==check(*args,d/"Proof.yuta",fn,x)==y
        broken = save("Broken",impl.read_text().replace(old,bad))
        # Recursive tails cannot be enumerated. Keep the symbolic equation.
        q, = check(args[0],broken,code=3)["residuals"]
        assert q["kind"]=="symbolic-mismatch" and q["actual"]!=q["expected"]
        assert q["variables"]["rest" if name=="List" else "a"]==q["domain"]
        assert "Bit" in q["domain"]

    s,i = EX/"B60/Spec.yuta",EX/"B61/Impl.yuta"
    assert check(s,i)=="verified Spec.RingTwo Impl.Slots"
    assert check(s,i,"--run","step","Pop(Full1(C,B))")=="Taken(One0(C), B)"
    check(s,i,"--run","take","Empty0",code=1,error="unknown function")
    bad = save("Reverse",i.read_text().replace("Taken(One0(a), b)","Taken(One0(b), a)"))
    issue, = check(s,bad,"--run","step","Pop(Empty0)",code=1)["residuals"]
    assert issue["law"]=="take1" and issue["variables"]=={}
    assert issue["input"]=="Pop(Full1(A, B))" and issue["actual"]=="Taken(One0(B), A)"
    assert issue["expected"]=="Taken(One0(A), B)"
    check(s,save("Illegal",i.read_text().replace("Taken(One0(a), b)","Taken(One0(a), a)")),
          code=1,error="must be used once")
    check(save("Missing",s.read_text().split("  law take1")[0]+"}"),i,code=1,error="invalid law coverage")

    # A valid, closed input must not run if a different input remains open.
    s,i = EX/"B61/NatSpec.yuta",EX/"B61/NatFold.yuta"
    report = check(s,i,"--run","same","Zero",code=3)
    assert (report["spec"],report["impl"])==("Natural","Recursive")
    q, = report["residuals"]
    assert (q["operation"],q["law"],q["kind"])==("same","step","needs-constructor")
    assert q["input"]==q["expected"]=="Succ(k)" and q["actual"] is None
    assert q["domain"]==q["codomain"]=="Natural.Nat"
    assert q["variables"]=={"k":"Natural.Nat"} and q["focus"]=={"name":"k","type":"Natural.Nat"}
    assert check(s,save("Plain",i.read_text().replace("fold x","case x"))).startswith("verified ")
    multi = s.read_text().replace("  law base", """  fn reuse copy(linear x: Nat): Nat;
  law zero : copy(Zero) = Zero;
  law next : copy(Succ(t)) = Succ(t);
  law base""")
    two = i.read_text().rstrip()[:-1]+" fn copy(v) { same(v) } }"
    qs = check(save("Multi",multi),save("Two",two),code=3)["residuals"]
    assert [(x["law"],x["variables"]) for x in qs]==[("step",{"k":"Natural.Nat"}),("next",{"t":"Natural.Nat"})]

    s = EX/"B32/Identity.yuta"
    def box(body):
        return "Impl I : Spec.Identity { fn same(x) { "+body+" } }"
    for a,b in product(("x","One(A)","One(B)"), repeat=2):
        impl = save("Mix",box("case x { One(A) => "+a+"; One(B) => "+b+"; }"))
        wrong = int(a=="One(B)")+int(b=="One(A)")
        if wrong:
            rows = check(s,impl,code=1)["residuals"]
            assert len(rows)==wrong and all(r["kind"]=="counterexample" for r in rows)
        else:
            assert check(s,impl).startswith("verified ")
            if (a=="x")!=(b=="x"):
                for mode in ("fields","whole"):
                    certificate = "Proof T : Spec.Identity for Impl.I { fn identity { "+mode+" One(v); } }"
                    check(s,impl,save("Wrong",certificate),code=1,error="wrong evidence")
    check(s,impl,save("Empty",""),code=1,error="Proof")
    check(s,impl,"--run","same",code=2,error="usage:")
    tower = " ".join(f"fn reuse g{j}(linear t: Box): Box {{ g{j-1}(g{j-1}(t)) }}" for j in range(1,18))
    t = box("g17(x)")[:-1]+"fn reuse g0(linear t: Box): Box { t } "+tower+" }"
    issue, = check(s,save("Tower",t),code=3)["residuals"]
    assert issue["kind"]=="budget" and issue["variables"]=={"v":"Identity.Bit"}
    # A matching finite enumeration alone does not discharge an open equation.
    unit = """Spec U { inductive Unit { Only; } inductive Pair { Both(Unit,Unit); }
      fn reuse keep(linear z: Pair): Pair; law id : keep(Both(x,y)) = Both(x,y); }"""
    swap = "Impl S : Spec.U { fn keep(z) { case z { Both(x,y) => Both(y,x); } } }"
    issue, = check(save("Unit",unit),save("Swap",swap),code=3)["residuals"]
    assert issue["kind"]=="symbolic-mismatch" and len(issue["variables"])==2
    print("B6.1e CLI verified / rejected / usage / pending", counts)


if __name__ == "__main__":
    with TemporaryDirectory() as root:
        suite(Path(root))
