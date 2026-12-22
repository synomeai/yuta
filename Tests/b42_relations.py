"""Compare the factored draft relation with independent calls to verify."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
from b41_goals import check, EX, VM, FORMAT, DRAFT

BASE = EX / "B42"
SPEC = BASE / "Spec.yuta"
DRAFT42 = (BASE / "Draft.yuta").read_text()
PROOF = (BASE / "Proof.yuta").read_text()
NAMES = ("?first", "?second", "?third", "?fourth")


def report(path, *flags, spec=SPEC):
    raw = json.loads(check("goals", spec, path, *flags, status=3))
    assert raw["status"] == "pending"
    for group in raw["groups"]:
        for h in group["holes"]:
            line = path.read_text().splitlines()[h["line"]-1]
            assert line[h["column"]-1:h["endColumn"]-1] == h["hole"]
            support = {r["terms"][h["hole"]] for r in group["rows"]}
            assert support == set(h["candidates"])
            if h["state"] != "assigned":
                assert h["state"] == ("forced" if len(support) == 1 else "deferred")
    return raw["groups"]


def expand(groups):
    answer = set()
    for rows in product(*(g["rows"] for g in groups)):
        terms = {k:v for r in rows for k,v in r["terms"].items()}
        answer.add(tuple(terms[n] for n in NAMES) + tuple(r["binding"] for r in rows))
    return answer


def fill(pins):
    src = DRAFT42
    for n,v in pins:
        src = src.replace(n,v)
    return src


def main(tmp):
    impl, proof = tmp/"Impl.yuta", tmp/"Proof.yuta"
    oracle = set()
    # Neither question marks nor private witnesses enter this oracle.
    for values in product(("A","src"), ("A","src"), ("B","src"), ("B","src"),
                          ("fields","whole"), ("fields","whole")):
        impl.write_text(fill(zip(NAMES, values)))
        proof.write_text(PROOF.replace("whole A", values[4]+" A")
                              .replace("fields B", values[5]+" B"))
        p = subprocess.run([VM, "verify", SPEC, impl, proof], capture_output=True, timeout=30)
        assert p.returncode in (0,1)
        if p.returncode == 0:
            oracle.add(values)
    assert len(oracle) == 9
    impl.write_text(DRAFT42)
    groups = report(impl)
    assert len(groups) == 2 and [len(g["rows"]) for g in groups] == [3,3]
    assert expand(groups) == oracle
    check("verify", SPEC, impl, BASE/"Proof.yuta", status=1)
    for group in groups:
        for row in group["rows"]:
            assert sum(map(len,row["uses"].values())) == int(row["binding"] == "whole")
    count = 0
    for partial in product(*[(None,x,"src") for x in "AABB"]):
        pins = [(k,v) for k,v in zip(NAMES,partial) if v]
        flags = [x for k,v in pins for x in ("--set",k,v)]
        expected = {r for r in oracle if all(v is None or v==w for v,w in zip(partial,r))}
        if not expected:
            check("goals", SPEC, impl, *flags, status=1)
        else:
            live = report(impl, *flags)
            assert expand(live) == expected
            assert live == report(impl, *[x for k,v in reversed(pins) for x in ("--set",k,v)])
            assert {h["hole"] for g in live for h in g["holes"] if h["state"]=="assigned"} == dict(pins).keys()
        # Reparse an actual edited file with no flags. Entirely filled
        # branches disappear from the diagnostic and their binding is fixed.
        if len(pins) < 4:
            impl.write_text(fill(pins))
            if not expected:
                check("goals", SPEC, impl, status=1)
            else:
                fresh = report(impl)
                by_input = {g["input"]:g for g in fresh}
                reconstructed = []
                for i,mark in enumerate("AB"):
                    names = NAMES[2*i:2*i+2]
                    known = {n:v for n,v in pins if n in names}
                    if len(known) == 2:
                        assert mark not in by_input
                        binding = "whole" if "src" in known.values() else "fields"
                        reconstructed.append({"rows":[{"terms":known,"binding":binding}]})
                    else:
                        g = by_input[mark]
                        for row in g["rows"]:
                            row["terms"].update(known)
                        reconstructed.append(g)
                assert expand(reconstructed) == expected
            impl.write_text(DRAFT42)
        count += 1
    # Selecting evidence before an expression leaves a correlated pair.
    whole = ("--binding","?first","whole")
    assert expand(report(impl,*whole)) == {r for r in oracle if r[4]=="whole"}
    pinned = report(impl,*whole,"--set","?first","A")
    assert pinned[0]["holes"][1]["candidates"] == ["src"]
    assert pinned[1] == groups[1]
    for flags in [(*whole,"--binding","?second","fields"), ("--set","?first","B"),
                  ("--set","?unknown","src"), ("--set","?first","A","--set","?first","src"),
                  ("--binding","?first","fields","--set","?second","src")]:
        check("goals", SPEC, impl, *flags, status=1)
    check("goals", SPEC, impl, "--set","?first","?second", status=2)
    # Editing in place and dropping an assignment reconstructs the original set.
    for term in ("src","A","src"):
        constrained = report(impl,"--set","?first",term)
        impl.write_text(fill([("?first",term)]))
        edited = report(impl)
        for r in edited[0]["rows"]:
            r["terms"]["?first"] = term
        assert expand(edited) == expand(constrained)
        impl.write_text(DRAFT42)
        assert report(impl) == groups
    impl.write_text(DRAFT42.replace("?fourth","?first"))
    check("goals", SPEC, impl, status=1)
    impl.write_text(DRAFT42.replace("Both(?first, ?second)","?both"))
    nested = report(impl)[0]
    assert set(nested["holes"][0]["candidates"]) == {"Both(A, A)","Both(src, A)","Both(A, src)"}
    assert len(report(impl,"--set","?both","Both(A,src)")[0]["rows"]) == 1
    impl.write_text(DRAFT.replace("Cons(x, ?rest)", "Cons(?head, ?rest)")
                    .replace("Ok(ys) => ys", "Ok(ys) => ?output"))
    a,b = report(impl,spec=FORMAT)
    assert a["rows"][0]["uses"] == {"?head":["x"],"?rest":["tail"]}
    assert b["rows"][0]["uses"] == {"?output":["ys"]}
    check("goals",FORMAT,impl,"--set","?head","x","--set","?rest","Cons(x,tail)",status=1)
    # 3**16 combinations of independent clauses require only 48 rows.
    marks = [f"M{i}" for i in range(16)]
    wide = tmp/"Wide.yuta"
    wide.write_text("Spec Wide { inductive Mark { " + "".join(m+";" for m in marks)
                   + " } inductive Pair { Both(Mark, Mark); } fn reuse route(linear m: Mark): Pair;"
                   + "".join(f"law l{i} : route({m}) = Both({m}, {m});" for i,m in enumerate(marks)) + "}")
    impl.write_text("Impl Many : Spec.Wide { fn route(src) { case src { "
                    + "".join(f"{m} => Both(?a{i}, ?b{i});" for i,m in enumerate(marks)) + " } } }")
    assert [len(g["rows"]) for g in report(impl,spec=wide)] == [3]*16
    print(f"B4.2: 64 verifier calls, {len(oracle)} accepted tuples, {count} partial assignments, evidence, edits and scope passed")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        main(Path(folder))
