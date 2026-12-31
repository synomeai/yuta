"""Run in EVD. Fixtures and the Lean driver live only under .work."""
from collections import Counter
from pathlib import Path
import os
import random
import subprocess
from tempfile import TemporaryDirectory
from limit import run

OLD = "../MN/.lake/build/bin/yuta"
NEW = ".lake/build/bin/yuta"
HEAD = """Spec S {
 data B { A; Z; }
 data N { 0; S(N) = 1; }
 data P(N) { T(index n:N): P(n); }
 fn same(n:N):N { match n { 0 => 0; S(x) => S(x); } }
 data Later(n:N,p:P(n)) { F(x:N, p:P(same(x))): Later(same(x),p); }
 data R(N,N) { Both(MODE n:N):R(n,n); }
 data G(N) { G(ghost n:N):G(n); }
 data H(N) { H(erase n:N):H(n); }
 data D(N) { W(MODE n:N, h:P(n)): D(n); }
 data M { First; Next(U); }
 data U { Leaf; More(M); }
 data E(M) { Fst(x:M): E(x); }
 data Q(B -> B) { Rf(g:B -> B): Q(g); }
 fn flip(x:B): B { match x { A => Z; Z => A; } }
"""
DRIVER = """
end Previous

def main (files : List String) : IO Unit := do
  let mut total := 0
  let mut old := 0
  let mut new := 0
  for file in files do
    let src ← IO.FS.readFile file
    let .ok ms := parse file src | throw (IO.userError file)
    let .ok b := certify build ms | throw (IO.userError file)
    let w := b.val.world
    for (k,e) in w.fns do
      let .done f := e.state | continue
      unless f.law && k == f.key do continue
      let .ok (.pi _ _ a p) := compute (expand w.defs f.ty) | throw (IO.userError k)
      for n in [0,1,2,3] do
        total := total+1
        let before := Previous.valuesOf w.env n a
        let vs := valuesOf w.env n a
        old := old + before.length
        new := new + vs.length
        unless before.all vs.contains do throw (IO.userError s!"lost {file} {k} {n}")
        for v in vs do
          let y := Expr.app (.global k) v
          unless w.env.kernel.accepts v a && w.env.kernel.accepts y (subst [v] p) &&
              (w.env.constant "probe" .index a v).isOk do
            throw (IO.userError s!"type {file} {k} {n} {w.print [] v}")
  IO.println s!"depth/type {total}, old {old}, new {new}"
"""


def invoke(*cmd, codes=(0,)):
    p = run(cmd, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    assert p.returncode in codes, (cmd[:3], p.stdout)
    return p.stdout


def probe(tmp, rng):
    # Use exactly MN's enumerator on the same kernel environments as EVD.
    src = Path("../MN/Yuta/Surface/Sample.lean").read_text()
    previous = src[src.index("mutual\n"):src.index("/-- Whether a normal term")]
    driver = tmp / "SampleCheck.lean"
    driver.write_text("import Yuta.Surface.Compare\nopen Surface UK2 Yuta.Term.Expr\n"
                      "namespace Previous\n" + previous + DRIVER)
    files = []
    for j in range(16):
        path = tmp / f"s{j}.yuta"
        n, m, k = (rng.randrange(6) for _ in range(3))
        tree = rng.choice(["First", "Next(Leaf)", "Next(More(First))", "Next(More(Next(Leaf)))"])
        types = [f"Later({n},T({n}))", f"R({n},{m})", f"R({m},{m})",
                 f"G({k})", f"H({n})", f"D({m})", f"E({tree})", "Q(flip)",
                 f"S({k}) == S({k})", f"S({n}) == S({m})", "(x:N, P(x))", f"P({n})"]
        mode = rng.choice(["", "index", "ghost", "erase"])
        path.write_text(HEAD.replace("MODE", mode) + "".join(
            f" law test{i}(h:{ty}): A == Z;\n" for i, ty in enumerate(types)) + "}\n")
        files.append(path)
    os.environ["LEAN_PATH"] = str(Path(".lake/build/lib/lean").resolve())
    print(invoke(os.getenv("LEAN", "lean"), "-j2", "-M1250", "--run", driver, *files), flush=True)


def compare(tmp, rng):
    # Each case has an independently checked bad model and a good implementation.
    a, b, i, good, out = (tmp / f"{name}.yuta" for name in ("a", "b", "i", "good", "out"))
    counts = Counter()
    for j in range(32):
        n, mode = rng.randrange(6), rng.choice(["", "ghost", "erase", "index"])
        right, wrong = rng.sample("AZ", 2)
        src = ("Spec S { data N { 0; S(N) = 1; } data B { A; Z; } "
               f"data D(N) {{ W({mode} n:N):D(n); }} fn f:B; ")
        a.write_text(src + "}")
        b.write_text(src + f"law l(h:D({n})): f == {right}; }}")
        i.write_text("Impl I : S { fn f { %s } }" % wrong)
        good.write_text("Impl J : S { fn f { %s } } Proof P : S(J) { law l(h) { refl } }" % right)
        assert invoke(NEW, b, good).strip() == "checked"
        assert invoke(NEW, "run", a, i, "--", "S.f").strip() == wrong
        changed = []
        for exe in (OLD, NEW):
            msg = invoke(exe, "compare", a, i, "--", b, codes=(0, 1))
            hit = msg.startswith("weaker")
            assert hit == (exe == NEW or n < 2), (n, msg)
            if hit:
                assert f"is false at h = W({n})" in msg, msg
            else:
                assert msg.startswith("undecided"), msg
            filled = invoke(exe, "fill", b)
            assert ("// needed," in filled) == hit, filled
            out.write_text(filled)
            assert invoke(exe, b, out).strip() == "checked", filled
            changed.append(hit)
        counts[tuple(changed)] += 1
    print("compare and fill (MN,EVD)", counts)


if __name__ == "__main__":
    Path(".work").mkdir(exist_ok=True)
    os.environ["TMPDIR"] = str(Path(".work").resolve())
    with TemporaryDirectory(dir=".work") as folder:
        rng = random.Random(1227)
        probe(Path(folder), rng)
        compare(Path(folder), rng)
