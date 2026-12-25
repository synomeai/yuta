"""Single named expression holes. Only the recipient executable is used."""
import json
from pathlib import Path
import re
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
VM = ROOT / ".lake/build/bin/yuta-old"
EX = ROOT / "Examples"
FORMAT = EX / "B30/Format.yuta"
DIRECT = EX / "B30/direct"
DRAFT = (EX / "B41/Draft.yuta").read_text()


def check(*args, status=0):
    p = run([VM, *args], text=True, capture_output=True, timeout=30)
    assert p.returncode == status, (args, status, p.returncode, p.stdout, p.stderr)
    if status in (1, 2):
        assert p.stderr and not p.stdout
        return p.stderr
    assert not p.stderr
    return p.stdout.strip()


def inspect(spec, file, text):
    file.write_text(text)
    report = json.loads(check("goals", spec, file, status=3))
    assert file.read_text() == text and report["status"] == "pending"
    assert report["file"] == str(file)
    line = text.splitlines()[report["line"] - 1]
    assert line[report["column"] - 1:report["endColumn"] - 1] == report["hole"]
    assert report["law"] in report["pendingProofs"]
    assert report["expected"] and report["alternatives"]
    return report


def expressions(src):
    # Each subtree of every case result in the reference files.
    for arm in re.finditer(r"=> ([^;]+);", src):
        for token in re.finditer(r"\w+", arm[1]):
            begin, end = (arm.start(1)+i for i in token.span())
            if src[end] == "(":
                depth = 1
                end += 1
                while depth:
                    depth += (src[end] == "(") - (src[end] == ")")
                    end += 1
            yield begin, end


def main(tmp):
    path = tmp / "draft with spaces.yuta"
    proof = DIRECT / "Proof.yuta"
    check("goals", FORMAT, status=2)
    goal = inspect(FORMAT, path, DRAFT)
    assert goal["expected"] == "Format.List(Byte)" and goal["requiredResult"] == "tail"
    assert goal["function"] == "upgrade" and goal["law"] == "success"
    assert goal["alternatives"] == [{"binding":"fields", "context":[
        {"mode":"linear","name":"x","type":"Format.Byte","used":1,"required":0},
        {"mode":"linear","name":"tail","type":"Format.List(Byte)","used":0,"required":1}]}]
    check("verify", FORMAT, path, proof, status=1)
    for wrong in ["x", "Nil", "Cons(x, tail)"]:
        path.write_text(DRAFT.replace("?rest", wrong))
        check("verify", FORMAT, path, proof, status=1)
    path.write_text(DRAFT.replace("?rest", "tail"))
    assert check("verify", FORMAT, path, proof, "upgrade", "Cons(V1, Cons(Data, Nil))") == (
        "Ok(Cons(V2, Cons(Data, Nil)))")
    moved = inspect(FORMAT, path, "\n\n" + DRAFT.replace("?rest", "  ?next"))
    assert moved["line"] == goal["line"]+2 and moved["column"] == goal["column"]+2
    assert moved["alternatives"] == goal["alternatives"]
    head = inspect(FORMAT, path, DRAFT.replace("Cons(x, ?rest)", "Cons(?head, tail)"))
    assert head["expected"] == "Format.Byte"
    assert [(v["name"], v["used"], v["required"]) for v in
            head["alternatives"][0]["context"]] == [("x",0,1), ("tail",1,0)]
    whole = inspect(FORMAT, path, (DIRECT/"Impl.yuta").read_text().replace(
        "Err(Unknown, source0)", "Err(?reason, source0)", 1))
    assert whole["pattern"] == "Cons(V2, _)" and whole["argument"] == "source0"
    assert whole["alternatives"] == [{"binding":"whole", "context":[
        {"mode":"linear","name":"source0","type":"Format.List(Byte)","required":0,"used":1}]}]
    for bad in ["?", "?_", "?a ?b", "?a(tail)", "? rest", "?fn", "tail"]:
        path.write_text(DRAFT.replace("?rest", bad))
        check("goals", FORMAT, path, status=1)
    for bad in [DRAFT.replace("Cons(x, ?rest)", "Cons(?rest, ?rest)"),
                DRAFT.replace("Cons(V2, Cons(x", "Cons(V1, Cons(x"),
                DRAFT.replace("Ok(ys) => ys;", "Ok(ys) => Nil;"),
                DRAFT.replace("Ok(ys) => ys;", ""),
                DRAFT.replace("case source0", "fold source0"),
                DRAFT.replace("Cons(x, tail)", "Cons(_, tail)"),
                DRAFT.replace("case source0", "case ?bad").replace("?rest", "tail")]:
        path.write_text(bad)
        check("goals", FORMAT, path, status=1)
    # A nullary pattern admits either reconstructing Nil or consuming the input.
    text = (DIRECT / "Impl.yuta").read_text()
    nullary = inspect(FORMAT, path, text.replace("Err(Missing, source0)", "Err(Missing, ?e)"))
    assert {a["binding"] for a in nullary["alternatives"]} == {"whole","fields"}
    # Same symbolic result, but the term and the proof must agree on binding.
    assert nullary["requiredResult"] == "Nil"
    evidence = tmp / "evidence.yuta"
    for term, required in [("source0", "whole"), ("Nil", "fields")]:
        path.write_text(text.replace("Err(Missing, source0)", f"Err(Missing, {term})"))
        for binding in ("whole", "fields"):
            evidence.write_text(proof.read_text().replace("whole Nil;", f"{binding} Nil;"))
            check("verify", FORMAT, path, evidence, status=0 if binding == required else 1)
    whole = inspect(FORMAT, path, text.replace("Err(Unknown, source0)", "Err(Unknown, ?xs)", 1))
    assert whole["alternatives"] == [{"binding":"whole", "context":[
        {"mode":"linear","name":"source0","type":"Format.List(Byte)","required":1,"used":0}]}]
    # End-to-end: remove each expression, inspect, put back the actual source,
    # then replay the original proof. No auto-acceptance of a private witness.
    count = 0
    for spec, folder in [(FORMAT, DIRECT), (FORMAT, EX/"B30/rebuild"),
                         (EX/"B32J/Spec.yuta", EX/"B32J")]:
        text = (folder/"Impl.yuta").read_text()
        for start, end in expressions(text):
            draft = text[:start] + "?part" + text[end:]
            r = inspect(spec, path, draft)
            assert r["hole"] == "?part"
            check("verify", spec, path, folder/"Proof.yuta", status=1)
            path.write_text(draft.replace("?part", text[start:end]))
            check("verify", spec, path, folder/"Proof.yuta")
            count += 1
    print(f"B4.1: {count} subtree edits replayed, context, positions and rejection tests passed")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        main(Path(folder))
