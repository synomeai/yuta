"""Induction invariants are proposals. Recheck each with the unchanged Spec."""
import random
import re
from pathlib import Path

from search import yuta
from window_variants import reorder

HERE = Path(__file__).with_name("InductionSpecs")
SIZES = {"Dial": (3, 6), "Door": (2, 8), "Marker": (1, 6), "Pulses": (2, 8), "Rail": (3, 5),
         "Signal": (3, 5), "Transfer": (2, 4), "Lending": (12, 16)}


CONDITIONS = HERE.with_name("InductionConditions")


def variant(text, modes, seed):
    rng = random.Random(seed)
    text = re.sub(r"//[^\n]*", "", text)
    if "books" in modes:
        text = re.sub(r"\b(Novel|Atlas)\b", lambda m: "Atlas" if m[0] == "Novel" else "Novel", text)
    if "args" in modes:
        # Product with a singleton makes argument order observable even
        # for an interface whose only undefined operation is unary.
        hole = re.search(r"fn (\w+)\((\w+: \w+)\): \w+;", text)
        if hole:
            op = hole[1]
            text = re.sub(r"\b" + op + r"\(", op + "(unit, ", text)
            text = text.replace("fn " + op + "(unit, ", "fn " + op + "(unit: Unit, ")
            text = re.sub(r"(law \w+\()", r"\1unit: Unit, ", text)
            text = text.replace("  data ", "  data Unit { U; }\n  data ", 1)
        binders = re.findall(r"(?:fn|law|data) (\w+)\(([^()]*)\)", text)
        for data in re.findall(r"data \w+\s*\{([^{}]*)\}", text):
            binders.extend(re.findall(r"(\w+)\(([^()]*)\)", data))
        for name, params in binders:
            order = list(range(len(params.split(","))))
            if len(order) < 2:
                continue
            rng.shuffle(order)
            if order == sorted(order):
                order.reverse()
            text = reorder(text, name, order)
    head, body = text.strip()[:-1].split("{", 1)
    parts = [p.strip() for p in re.split(r"(?m)(?=^  (?:data|fn|law) )", body) if p.strip()]
    if "duplicate" in modes:
        laws = [p for p in parts if p.startswith("law ")]
        parts.extend(re.sub(r"^law (\w+)", r"law copy_\1", p) for p in laws)
    if "ctors" in modes:
        def shuffle(m):
            ctors = [s.strip() for s in m[1].split(";") if s.strip()]
            rng.shuffle(ctors)
            return "{ " + "; ".join(ctors) + "; }"
        parts = [re.sub(r"\{([^{}]*)\}", shuffle, p) if p.startswith("data ") else p for p in parts]
    if "laws" in modes:
        laws = [p for p in parts if p.startswith("law ")]
        parts = [laws.pop() if p.startswith("law ") else p for p in parts]
    if "decls" in modes:
        rng.shuffle(parts)
    text = head + "{\n  " + "\n  ".join(parts) + "\n}"
    if "rename" in modes:
        names = {}
        def rename(m):
            x = m[0]
            if x in ("Spec", "data", "fn", "law", "match", "_"):
                return x
            return names.setdefault(x, ("K" if x[0].isupper() else "v") + str(len(names)))
        text = re.sub(r"\b\w+\b", rename, text)
    return text


def check(name, spec):
    code, out = yuta("fill", "$0", texts=[spec])
    if name == "Counting":
        assert code == 1 and "no conclusion" in out and "contradiction:" not in out, out
        assert "synchronized:" in out and "Count" in out and "infinitely many values" in out, out
        return
    n, m = SIZES[name]
    assert code == 0 and "// induction window: checked solution" in out, (spec, out)
    assert "Impl " in out and "Proof " in out and f"{n} of {m} tuples" in out, (spec, out)
    assert yuta("$0", "$1", texts=[spec, out]) == (0, "checked"), (spec, out)


def check_condition(name, spec):
    code, out = yuta("fill", "$0", texts=[spec])
    if name == "BadMeter":
        assert code == 1 and "contradiction:" in out, out
        # 仕様を埋める証明ではなく、矛盾だけを証明している。
        assert out.count("Proof ") == 1 and "Proof Contradiction : Refutation" in out, out
        again = out[out.index("Spec Refutation"):]
        status, msg = yuta("$0", "$1", texts=[spec, again])
        assert status == 0 and msg.splitlines()[0] == "checked, open: BadMeter.never_full", msg
        assert "warning: contradiction: nothing can satisfy BadMeter.never_full" in msg, msg
        assert out.startswith("// induction window:") and "no conclusion" in out.splitlines()[0], out
        return
    assert code == 0 and "Proof " in out, (spec, out)
    # Ballot's unused default reduces away even on an open input.
    if name != "Ballot":
        assert out.startswith("// induction window: checked solution"), (spec, out)
    assert yuta("$0", "$1", texts=[spec, out]) == (0, "checked"), (spec, out)


if __name__ == "__main__":
    for path in sorted(CONDITIONS.glob("*.yuta")):
        check_condition(path.stem, path.read_text())
    for name in ["Channels", "Network", "Ticket"]:
        text = (CONDITIONS / (name + ".yuta")).read_text()
        check_condition(name, variant(text, ["rename", "args", "ctors", "decls", "duplicate"], 33))
    for name in [*SIZES, "Counting"]:
        check(name, (HERE / (name + ".yuta")).read_text())
    for name in ["Signal", "Lending"]:
        text = (HERE / (name + ".yuta")).read_text()
        check(name, variant(text, ["books", "rename", "args", "ctors", "decls", "duplicate"], 25))
    # The same invariant can fill just a proof, with no implementation hole.
    direct = (HERE / "Signal.yuta").read_text().replace("fn display(c: Clock): Aspect;", "")
    direct = direct.replace("display(c)", "cycle(c)").replace("normal(c: Clock): mode(cycle(c))",
                                                            "normal(window1_holds: Clock): mode(cycle(window1_holds))")
    code, out = yuta("fill", "$0", texts=[direct])
    assert code == 0 and "Proof " in out and "Impl " not in out and "3 of 5 tuples" in out, out
    assert yuta("$0", "$1", texts=[direct, out]) == (0, "checked")
    print("induction: 8 invariants, 9 conditions, 5 mixed variants, proof alone, infinite counters inconclusive")
