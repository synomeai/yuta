"""B4.0 recipient experiment. No agent, generator or changes to the checkout."""
from dataclasses import dataclass, replace
from itertools import product
from pathlib import Path
import re
from subprocess import run
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "Examples/B31"
YUTA = ROOT / ".lake/build/bin/yuta-old"


@dataclass(frozen=True)
class Basis:
    target: str
    cells: str


@dataclass(frozen=True)
class Offer:
    proposed: Basis
    code: str
    proof: str
    cells_code: str
    cells_proof: str


def read(folder, name):
    return (EX / folder / (name + ".yuta")).read_text()


def replay(basis, offer, arg, *, rejection=None):
    # Use the recipient's snapshot for both specifications. Candidate
    # implementation and proof may vary. Never read its claimed verdict.
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        cells = directory / "Cells"
        cells.mkdir()
        target = directory / "Order.yuta"
        target.write_text(basis.target)
        (cells / "Spec.yuta").write_text(basis.cells)
        (cells / "Impl.yuta").write_text(offer.cells_code)
        (cells / "Proof.yuta").write_text(offer.cells_proof)
        impl, proof = directory / "Impl.yuta", directory / "Proof.yuta"
        impl.write_text(offer.code)
        proof.write_text(offer.proof)
        p = run([YUTA, "replay", target, cells, impl, proof, arg],
                capture_output=True, text=True, cwd=directory, timeout=20)
        if rejection is None and p.returncode == 0:
            return p.stdout.strip()
        if p.returncode != 1 or not rejection or rejection not in p.stderr:
            raise RuntimeError((p.returncode, p.stderr))
        return None  # no successful replay; not evidence of impossibility


def assess(basis, offer, arg, *, rejection=None):
    changes = tuple(key for key in ("target", "cells")
                    if getattr(basis, key) != getattr(offer.proposed, key))
    return changes, replay(basis, offer, arg, rejection=rejection)


def swap(src):
    return re.sub(r"\b(Low|High)\b", lambda m: "High" if m[0] == "Low" else "Low", src)


def mirror(src):
    return re.sub(r"\b(left|right)\b", lambda m: "right" if m[0] == "left" else "left", src)


def row(bits):
    return "Quad(" + ", ".join(("Low", "High")[bit] for bit in bits) + ")"


def main():
    # For this experiment the reference texts are chosen before any edits.
    basis = Basis(read("", "Order"), read("Cells", "Spec"))
    base = Offer(basis, read("Order", "Impl"), read("Order", "Proof"),
                 read("Cells", "Impl"), read("Cells", "Proof"))
    arg = row([1,0,1,0])
    expected = row([0,0,1,1])
    other = replace(base, code=mirror(base.code), proof=mirror(base.proof))
    assert other.code != base.code
    for bits in product(range(2), repeat=4):
        for offer in (base, other):
            assert assess(basis, offer, row(bits)) == ((), row(sorted(bits)))
    stale = replace(other, proof=base.proof)
    assert assess(basis, stale, arg, rejection="derivation and implementation disagree") == ((), None)

    # A renamed weak specification can have the exact same public name.
    weak = replace(base, proposed=replace(basis, target=read("", "Weak").replace("Weak", "Order")),
                   code=read("Weak", "Impl").replace("Spec.Weak", "Spec.Order"),
                   proof=read("Weak", "Proof").replace("Spec.Weak", "Spec.Order"))
    assert replay(weak.proposed, weak, arg) == row([0]*4)
    assert assess(basis, weak, arg, rejection="wrong obligations") == (("target",), None)

    # Unchanged target, code and proof, new meaning of the imported enum.
    reverse = replace(base, proposed=replace(basis, cells=swap(basis.cells)),
                      cells_code=swap(base.cells_code), cells_proof=swap(base.cells_proof))
    assert replay(reverse.proposed, reverse, arg) == row([1,1,0,0])
    assert assess(basis, reverse, arg, rejection="wrong instantiation") == (("cells",), None)

    # A proposed text change and validity under the old basis are independent.
    whitespace = replace(base, proposed=replace(basis, target=basis.target + "\n"))
    assert assess(basis, whitespace, arg) == (("target",), expected)
    assert assess(basis, base, arg) == ((), expected)
    print("B4.0: 2 implementations x 16 inputs, stale proof, same-name weakening, "
          "reversed dependency and formatting-only change passed")


if __name__ == "__main__":
    main()
