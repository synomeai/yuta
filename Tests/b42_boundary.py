"""B4.2d/e. Compare independent contracts with the recipient's check."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from b42_relations import SPEC, BASE, PROOF, NAMES, VM, fill, report

# Fix the second branch and vary only A. The contract universe includes
# wrong evidence and illegal uses, even if goals has already pruned them.
universe = list(product(("A", "src"), ("A", "src"), ("fields", "whole")))


def classify(domain, target):
    if not domain:
        return "empty"
    if domain <= target:
        return "guaranteed"
    return "mixed" if domain & target else "impossible"


def main(tmp):
    impl, proof = tmp/"Impl.yuta", tmp/"Proof.yuta"
    accepted = set()
    for x,y,b in universe:
        impl.write_text(fill(zip(NAMES, (x,y,"B","B"))))
        proof.write_text(PROOF.replace("whole A", b+" A"))
        p = subprocess.run([VM, "verify", SPEC, impl, proof], capture_output=True, timeout=30)
        assert p.returncode in (0,1)
        if p.returncode == 0:
            accepted.add((x,y,b))
    def view(*args):
        rows = report(BASE/"Draft.yuta", *args)[0]["rows"]
        return {(r["terms"]["?first"],r["terms"]["?second"],r["binding"]) for r in rows}
    assert accepted == view() and len(accepted) == 3
    counts = dict.fromkeys(["empty","guaranteed","mixed","impossible"],0)
    for mask in range(1 << len(universe)):
        d = {x for i,x in enumerate(universe) if mask >> i & 1}
        kind = classify(d, accepted)
        counts[kind] += 1
        assert (kind == "guaranteed") == (bool(d) and all(x in accepted for x in d))
        assert (kind in ("mixed","guaranteed")) == any(x in accepted for x in d)
    assert counts == dict(empty=1, guaranteed=7, mixed=217, impossible=31)
    # Look for publicly shared columns that suffice to reconstruct all
    # choices by two providers. Left chooses first, right second + evidence.
    def lossless(keys):
        return all((x[0],y[1],y[2]) in accepted for x,y in product(accepted, repeat=2)
                   if all(x[i] == y[i] for i in keys))
    assert not lossless([]) and not lossless([2]) and lossless([0])
    assert view("--binding","?first","whole") == {("src","A","whole"),("A","src","whole")}
    print("B4.2d/e", counts, "binding alone insufficient, first choice sufficient")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        main(Path(folder))
