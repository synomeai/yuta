"""Regression check for fixed-bound calls in Lean's generated C (not a proof)."""
import re
from pathlib import Path

project = Path(__file__).resolve().parents[2]
ir = project / ".lake/build/ir"
symbol = re.compile(r"\blp_yuta_[A-Za-z0-9_]+")
definition = re.compile(
    r"^(?:LEAN_EXPORT |static )?[\w*]+ ((?:_init_)?lp_yuta_\w+)\([^;\n]*\)\s*\{", re.M
)
# Shared immutable constructor literals can be named after unrelated
# functions. In UK-H24 restrictVars reuses infer's literal for Type 0.
literal = re.compile(r"^static const lean_object\* (lp_yuta_\w+) = .*&_?\1_value;", re.M)
literals = set()
bodies = {}
for folder in ("Yuta/Kernel", "research"):
    for source in (ir / folder).glob("*.c"):
        if not (project / source.relative_to(ir).with_suffix(".lean")).is_file():
            continue
        code = source.read_text()
        literals.update(literal.findall(code))
        for match in definition.finditer(code):
            start = match.end()
            depth = 1
            for end in range(start, len(code)):
                if code[end] == "{":
                    depth += 1
                elif code[end] == "}":
                    depth -= 1
                    if depth == 0:
                        break
            bodies[match[1].removeprefix("_init_")] = code[start:end]


def reachable(entry):
    root = "lp_yuta_Yuta_Decision_Total_" + entry
    if root not in bodies:
        raise RuntimeError(f"missing compiled entry {root}")
    seen, pending = set(), [root]
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(symbol.findall(bodies.get(name, "")))
    return seen


legacy = "lp_yuta_Yuta_Term_Env_audit"
if legacy not in reachable("accept"):
    raise RuntimeError("control failed to detect the previous audit")
for entry in ("nf", "normalCertificate", "normalizeIn", "normalizeTyped", "audit", "accepts", "addFamily", "addGlobal", "checkIn", "checkBatch", "checkBatchIn", "checkNamed", "prepare", "finishBatch"):
    names = reachable(entry)
    bad = [n for n in names if n not in literals and re.match(
        r"lp_yuta_Yuta_Term_(Env_(audit|extend|rebuild)|limit|infer|computeAt|compute|Val_(eval|dispatch|readback)|norm|same|registerFamily)(?:$|_)", n
    ) or "1099511627776" in bodies.get(n, "")]
    bad += [n for n in names if re.match(r"lp_yuta_Yuta_Decision_(Total_seek|Direct_(test|old))(?:$|_)", n)]
    if bad or not any("Yuta_Decision_Direct_solve" in n for n in names):
        raise RuntimeError(f"inspect {entry}: forbidden calls {bad}, or missing Direct.solve")
    print(f"{entry}: Direct.solve reachable, no legacy evaluator or retry")


# Keep the inventory of direct references small across all compiled project
# modules. Deleted sources can leave stale C behind in incremental builds.
# Proof-only uses disappear during erasure. Surface also checks imports in Lean.
references = set()
legacy_symbol = re.compile(r"\blp_yuta_Yuta_Term_norm(?:___|\b)")
for source in ir.rglob("*.c"):
    module = source.relative_to(ir).with_suffix(".lean")
    if (project / module).is_file() and legacy_symbol.search(source.read_text()):
        references.add(module.as_posix())
if "lp_yuta_Yuta_Term_computeAt" not in bodies:
    raise RuntimeError("missing evaluator control, run lake build Research")
if references:
    raise RuntimeError(f"unexpected Yuta.Term.norm references: {sorted(references)}")
print("No Yuta.Term.norm references in generated project C")
