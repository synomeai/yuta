"""Regression tests for receiver scope and dependency elimination."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
ex = root / "Examples/Boundary"


def invoke(*args):
    return run([root / ".lake/build/bin/yuta-old", *args], cwd=root, capture_output=True,
               text=True, timeout=90)


def translate(folder):
    spec = folder / "Spec.yuta"
    contract = """Spec Example { model; operation(act,Bit,Bit); shape(Bit,Off,On);
      law(required,act,args(x(Bit)),same(act(x),reference(x))); }"""
    spec.write_text(contract)
    paths = []
    results = []
    for a, b in [("Off", "On"), ("On", "Off")]:
        src, proof = folder / f"{a}.yuta", folder / f"Proof{a}.yuta"
        src.write_text(f"""Spec Example {{ inductive Bit {{ Off; On; }} fn reuse act(linear x: Bit): Bit; }}
          Impl Test : Spec.Example {{ fn act(x) {{ case x {{ Off => {a}; On => {b}; }} }} }}""")
        proof.write_text(f"""Proof TestProof : Spec.Example for Impl.Test {{
          define(reference,args(x(Bit)),Bit,matchOn(x,arm(Off,{a}),arm(On,{b})));
          prove(required,induct(x)); }}""")
        paths.append((src, proof))
        results.append(invoke("verify", spec, src, proof, "act", "Off"))
    (f, p), (g, q) = paths
    switched = invoke("exchange", spec, f, g, "--proofs", p, q, "--run", "act", "Off")
    for r in [*results, switched]:
        assert r.returncode == 1 and "reference" in r.stderr and not r.stdout, r
    # A private implementation helper must not fill the same hole either.
    private = folder / "Helper.yuta"
    private.write_text(f.read_text().replace("fn act(x)", "fn reuse reference(linear b: Bit): Bit { b } fn act(x)").replace("Off => Off;", "Off => reference(Off);"))
    private_proof = folder / "PrivateProof.yuta"
    private_proof.write_text("Proof TestProof : Spec.Example for Impl.Test { prove(required,induct(x)); }")
    private_result = invoke("verify", spec, private, private_proof)
    assert private_result.returncode == 1 and "unknown or ambiguous symbol reference" in private_result.stderr, private_result
    print("unbound reference refused from both Proof and private Impl")
    # Control: receiver owns the meaning, provider supplies only the proof.
    spec.write_text(contract.replace("law(", "define(reference,args(x(Bit)),Bit,x); law("))
    proof = """Proof TestProof : Spec.Example for Impl.Test { prove(required,induct(x)); }"""
    p.write_text(proof)
    q.write_text(proof)
    good = invoke("verify", spec, f, p, "act", "Off")
    assert good.returncode == 0 and good.stdout.strip() == "Off", good
    bad = invoke("exchange", spec, f, g, "--proofs", p, q, "--run", "act", "Off")
    assert bad.returncode == 1 and not bad.stdout, bad
    print("receiver-defined reference: identity accepted, changed behavior refused")


def math(folder):
    src = (ex / "Reasoning.yuta").read_text()
    lib, spec = folder / "Reasoning.yuta", folder / "Tree.yuta"
    (folder / "Reflection.yuta").write_text((ex / "Reflection.yuta").read_text())
    spec.write_text((ex / "Traversal.yuta").read_text())
    args = ("verify", spec, "Examples/B64/Tree.yuta", "Examples/P1/TreeProof.yuta")
    lib.write_text(src)
    result = invoke(*args)
    assert result.returncode == 0, result
    for before, after, name in [
        ("arm(S(k),k)", "arm(S(k),S(k))", "retract"),
        ("arm(write(q),cell(concrete(q)))", "arm(write(q),concrete(q))", "correspondence"),
        ("arm(readBack(q),abstractRun(q))", "arm(readBack(q),S(abstractRun(q)))", "correspondence")
    ]:
        assert src.count(before) == 1
        lib.write_text(src.replace(before, after))
        bad = invoke(*args)
        assert bad.returncode == 1 and name in bad.stderr and not bad.stdout, bad
    print("left inverse and simulation: accepted with three mutations rejected")


def joint(folder):
    source = root / "Examples/P1/FIFO.yuta"
    spec = folder / "Joint.yuta"
    spec.write_text(source.read_text().replace("data(Ops,", """
      use(Attempt,TruthBit,Page,number,S);
      data(Ops,"""))
    lib = folder / "Attempt.yuta"
    text = (ex / "Reflection.yuta").read_text()
    lib.write_text(text.replace("Library Reflection", "Library Attempt").replace("lemma(joint,", "lemma(separate,").replace("combine(reflect(b),snoc(xs,x)));", """combine(reflect(b),snoc(xs,x)));
      lemma(fromInputs,args(reuseArg(xs,Seq),indexArg(x,E),n(number)),
        tensor(existsOf(v,B,same(less(size(xs),n),v)),same(size(cat(xs,singleton(x))),Succ(size(xs)))),
        combine(reflect(less(size(xs),n)),snoc(xs,x)));"""))
    bad = invoke("verify", spec, "Examples/B63/Ring.yuta", "Examples/P1/Proof.yuta")
    assert bad.returncode == 1 and "fromInputs: binder usage" in bad.stderr, bad
    print("independent bit accepted, active comparison on shared input refused")


with TemporaryDirectory() as temp:
    translate(Path(temp))
    math(Path(temp))
    joint(Path(temp))
