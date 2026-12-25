"""B0. The same consumer must survive exchange without private reduction."""
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory

import manifest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "Examples/B0"


def test(d):
    def call(args, files, error=None):
        # args: [--from SPEC] TARGET PROVIDER... [--with PROVIDER...]
        source = args[1] if args[0] == "--from" else None
        target, *names = args[2:] if source else args
        cut = names.index("--with") if "--with" in names else len(names)
        p = manifest.check(target, files, names[:cut], source, names[cut+1:], cwd=d)
        if error:
            assert p.returncode == 1 and error in p.stderr, (args, p)
        else:
            assert p.returncode == 0, (args,p)
        return p.stdout

    def write(text):
        path = d/"case.yuta"
        path.write_text(text)
        return [path]

    api = ["Flip.yuta","Restore.yuta","Twice.yuta","RoundTrip.yuta"]
    for f in api:
        copyfile(SOURCE/f,d/f)
    args = ["--from","Flip","Restore","Impl.Twice","Proof.RoundTrip"]
    assert "requires Spec.Flip: [flip, law]" in call(args,api)
    call(args,api[:-1],"unknown Proof.RoundTrip")
    for name in ("Direct","Rebuild"):
        path = name+".yuta"
        copyfile(SOURCE/path,d/path)
        both = [*args,"--with","Impl."+name,"Proof."+name+"Law"]
        assert "checked Spec.Restore" in call(both,[path,*reversed(api)])
        assert "checked Spec.Flip" in call(["Flip",*both[-2:]],[api[0],path])
    files = [*api,"Direct.yuta","Rebuild.yuta"]
    link = [*args,"--with","Impl.Direct","Proof.DirectLaw"]
    call([*args,"--with","Impl.Direct","Proof.RebuildLaw"],files,"needs Impl.Rebuild")
    call([*link,"Impl.Rebuild"],files,"exactly one")
    call([*args,"--with","Impl.Direct"],files,"law")

    # h would work if the concrete provider were inlined first.
    invalid = (d/api[-1]).read_text().replace(
        "law(A,x,y,lam index p: Pair(A). P(flip(A,p)),law(A,y,x,P,h))","h")
    call(link,[*api[:-1],*write(invalid),"Direct.yuta"],"Restore [Impl.Twice")
    call(args,[*api[:-1],*write(invalid)],"mismatch")
    wrong = (d/"Direct.yuta").read_text().replace(
        "split(pair, w: Pair(A), l, r, pack(Pair(A),r,l))","pair")
    call(link,[*api,*write(wrong)],"mismatch")
    # The provider's private names are not in scope in a consumer.
    hidden = (d/"Twice.yuta").read_text().replace("flip(A,input)","Direct(A,input)")
    call(link,[api[0],api[1],api[3],"Direct.yuta",*write(hidden)],"unknown name Direct")

    # Ghost references must be allowed in erased positions only.
    shared = (ROOT/"research/AfterA8.yuta").read_text()
    assert "checked" in call(["Share","Proof.Both"],write(shared))
    separate = shared.replace("  fn client(P,h)", "} Proof Use : Spec.Share for Proof.Both { fn client(P,h)")
    call(["Share","Proof.Use","Proof.Both"],write(separate))
    call(["Share","Proof.Use","Proof.Both"],write(separate.replace(" for Proof.Both","")),
         "undeclared dependency")
    call(["Share","Proof.Both"],write(shared.replace("ghost id","erase id")),"linearImport")

    def check(source, role="Impl.I", error=None):
        return call(["--from","In","Out",role],write(source),error)

    same = """Spec In { fn ghost id(many index P: U0, linear h: P): P; }
Spec Out { fn erase result(index P: U0, linear h: P): P; }
Proof H : Spec.Out { fn result(P,h) { id(P,h) } }"""
    check(same,"Proof.H")
    live = same.replace("erase result","reuse result").replace("Proof H","Impl I").replace(
        "result(index P","result(many index P")
    check(live,error="budget")
    call(["--from","In","Out","Impl.I","--with","Proof.Closed"],
         write(live+" Proof Closed : Spec.In { fn id(P,h) { h } }"),"budget")
    local = """Spec S { fn ghost id(many index P: U0, linear h: P): P;
      fn reuse run(many index P: U0, linear h: P): P; }
    Proof H : Spec.S { fn id(P,h) { h } }
    Impl I : Spec.S for Proof.H { fn run(P,h) { id(P,h) } }"""
    call(["S","Proof.H","Impl.I"],write(local),"linearImport")

    # A mandatory import can be forwarded once, but neither dropped nor
    # forwarded twice, even if each of the two columns is valid separately.
    for mode,role,header in [("linear","Impl.I","Impl I"),("erase","Proof.I","Proof I")]:
        start = f"Spec In {{ fn {mode} x: U1; }} Spec Out {{ fn {mode} a: U1;"
        check(start+" } "+header+" : Spec.Out { fn a { x } }",role)
        check(start+" } "+header+" : Spec.Out { fn a { U0 } }",role,"budget")
        check(start+f" fn {mode} b: U1; }} "+header+" : Spec.Out { fn a { x } fn b { x } }",
              role,"budget")
    check("""Spec In { fn index ty: U0; }
      Spec Out { fn reuse go(many linear x: U1): U1; }
      Impl I : Spec.Out { fn go(x) { (lam index A: U0. x)(ty) } }""")
    check("Spec In { fn index ty: U1; } Spec Out { fn linear x: U1; } "
          "Impl I : Spec.Out { fn x { ty } }",error="budget")
    check("Spec In { fn linear x: U1; } Spec Out { fn linear x: U1; } "
          "Impl I : Spec.Out { fn x { x } }",error="duplicate import")
    print("B0: independent client, exchange, abstract proof, ghost, resource budgets and index OK")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        test(Path(tmp))
