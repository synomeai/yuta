"""Partial induction never authorizes verification, even after a prior success."""
import json
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parents[1]
cli = root / ".lake/build/bin/yuta-old"
examples = root / "Examples/B64"
ring = root / "Examples/B63/Ring.yuta"


def inspect(law, src, proof, status, goals=True):
    options = ["--goals"] if goals else []
    p = run([cli, "induct", *options, examples / law, src, proof],
            text=True, capture_output=True, timeout=30)
    assert p.returncode == status, p
    if not goals:
        return p
    assert not p.stderr, p
    return json.loads(p.stdout)


with TemporaryDirectory() as tmp:
    proof = Path(tmp) / "partial.yuta"
    initial = (examples / "InitProof.yuta").read_text()
    proof.write_text(initial.replace("induct More(ih);", "").replace("induct One;", ""))
    goals = inspect("Initial.yuta", ring, proof, 1)
    assert [g["required"] for g in goals] == ["One", "More(ih)"], goals
    assert "case count" in inspect("Initial.yuta", ring, proof, 1, False).stderr
    proof.write_text(initial.replace("induct More(ih);", ""))
    [g] = inspect("Initial.yuta", ring, proof, 1)
    assert g["branch"] == "More" and "missing" in g["reason"], g
    assert g["domain"] == "Circular.Capacity" and g["codomain"] == "Circular.State", g
    assert "E" in g["scope"] and "elim" not in g["scope"] and "linear" in g["expected"]
    proof.write_text(initial)
    assert inspect("Initial.yuta", ring, proof, 0) == []
    assert "verified" in inspect("Initial.yuta", ring, proof, 0, False).stdout
    altered = Path(tmp) / "Bad.yuta"
    altered.write_text(ring.read_text().replace("i,S(j),b,S(e),q,w,h", "i,j,b,S(e),q,w,h"))
    [g] = inspect("Initial.yuta", altered, proof, 1)
    assert "equality mismatch" in g["reason"] and "got Ring" in g["reason"]
    assert "verified" not in inspect("Initial.yuta", altered, proof, 1, False).stdout
    proof.write_text((examples / "Front.yuta").read_text().replace("ih,field", "field,field"))
    [g] = inspect("Order.yuta", ring, proof, 1)
    assert g["required"] == "Snoc(ih, field)" and "ih required" in g["reason"]
    assert inspect("Order.yuta", ring, examples / "Front.yuta", 0) == []
print("B6.4c2: both observers, typed goals, strict rejection, resumption and stale proof rejection")
