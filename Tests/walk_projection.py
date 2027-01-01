"""After lake build yuta, check the shared recursion and both result projections.

Follow direct references including function pointers passed to lean_alloc_closure.
The emitting projection is a positive control for Lean's generated names.
"""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
ir = root / ".lake/build/ir/Yuta"
source = "\n".join((ir / ("Kernel_" + name)).read_text() for name in (
    "Walk.c", "Tables.c", "CodeTransport.c", "Decide.c",
    "Descent.c", "Checking.c", "ColumnCheck.c", "Realization.c", "ContextStrengthening.c", "Dependencies.c"))
functions = dict(re.findall(
    r"^(?:LEAN_EXPORT |static )?\w+\*? (\w+)\([^\n]*\)\{\n"
    r"(.*?)(?=^(?:LEAN_EXPORT |static )|\Z)", source, re.S | re.M))


def reachable(entry):
    pending = [name for name in functions if name.endswith(entry + "___redArg")]
    assert len(pending) == 1, (entry, pending)
    seen = set()
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(ref for ref in re.findall(r"\b\w+\b", functions[name])
                           if ref in functions)
    return "\n".join(name + "\n" + functions[name] for name in seen)


# The two logical projections must compile to one specialized traversal.
project = reachable("Yuta_Admission_CheckedTerm_projectCtx")
assert "Yuta_Typing_projectOnce" in project
assert "Yuta_Typing_collectCtx_spec" in project
assert "Yuta_Typing_shrinkCtx" not in project and "Yuta_Typing_fromOffset" not in project
assert "Yuta_Typing_dependencies(" not in project and "Yuta_Typing_projection(" not in project
for output in ("shrinkCtx", "fromOffset", "collectCtx"):
    workers = [body for name, body in functions.items()
               if "selectCtx___at" in name and name.endswith(f"_{output}_spec__0")]
    assert len(workers) == 1 and "lean_apply_" not in workers[0], output

# The column shares descent, but its context evidence is proof-only.
# Require direct specialized recursion even under binders, with no generic
# callback or joint checker allocated for each node.
column = reachable("Yuta_Typing_inferType")
assert "Yuta_Typing_walk" not in column and "Yuta_Admission_Known_" not in column
assert "WalkWith_descend___redArg(" not in column
# Observation proofs must erase even in suspended demands. Inspect the
# emitted clients as well as the type-only entry point.
for name in ("ColumnCheck.c", "Audit.c", "Walk.c"):
    client = (ir / ("Kernel_" + name)).read_text()
    for marker in ("Yuta_Typing_Accounting_", "Yuta_Typing_Column_account(",
                   "Yuta_Typing_Column_plans(", "Decision_Total_Via_recast(",
                   "WalkWith_descend_check", "WalkWith_descend_realize"):
        assert marker not in client, (name, marker)
# Each of fam, intro and elim resolves its declaration once. The usage
# projection consumes the evidence instead of running another head check.
assert column.count("Yuta_Typing_Sig_find(") == 3
for marker in ("Yuta_Typing_headR", "Decision_Total_Real_piR", "Decision_Total_Real_pairR",
               "Yuta_Typing_applyWith", "Yuta_Typing_packAt", "Yuta_Typing_constructorWith"):
    assert marker not in column, marker
steps = [body for name, body in functions.items()
         if name in column and "WalkWith_descend___at" in name
         and "Yuta_Typing_Column_check" in name and name.endswith("___redArg")
         and "lean_obj_tag" in body]
assert steps and all("lean_apply_" not in body for body in steps)
assert any("WalkWith_descend___at" in body for body in steps)

check = reachable("Yuta_Admission_walk")
cached = reachable("Yuta_Admission_DAG_cached")
cached_emit = reachable("Yuta_Admission_DAG_cachedBoth")
emit = reachable("Yuta_Admission_WalkWith_walkBoth")
check_entry = reachable("Yuta_Admission_sharedWalk")
emit_entry = reachable("Yuta_Admission_sharedWalkBoth")
# The common syntax dispatch and the choice of immediate substitution
# must inline in both cached and uncached traversals.
for path in (column, check, cached, emit, cached_emit):
    for marker in ("WalkWith_premises", "WalkWith_substituteAt",
                   "Answer_underBinder", "WalkFor_binder", "AnswerFor_sort"):
        assert marker not in path, marker

    # Passing the conversion laws to the syntax layer must not introduce
    # a callback or allocate a comparison closure per argument or branch.
    for role in ("args", "methods"):
        symbol = f"Yuta_Typing_{role}___"
        workers = [body for name, body in functions.items()
                   if symbol in name and name.endswith("___redArg") and name in path]
        assert workers and symbol + "redArg(" not in path, role
        assert all("lean_apply_" not in body and "lean_alloc_closure(" not in body
                   for body in workers), role

for part in ("WalkWith_descend", "WalkWith_rule"):
    assert all(part in path for path in (check, cached, emit, cached_emit)), part
for marker in ("WalkWith_writePair", "WalkWith_writeRedex", "Surface_Machine_Direct_",
               "WalkWith_writeLam", "WalkWith_writeSplit", "WalkWith_writeElim"):
    assert marker in emit, f"update generated C marker {marker}"
    assert marker not in check, f"emission remains reachable from walk: {marker}"
    assert marker not in cached, f"emission remains reachable from cached: {marker}"
    assert marker not in check_entry, f"emission in check-only entry: {marker}"
    assert marker in cached_emit and marker in emit_entry, f"missing cached emission: {marker}"

# Formation suspends one demand. Application and packing also suspend
# emission. No child needs a continuation or a conversion to logical Uses.
for rule, closures in (("piW", 1), ("sigmaW", 1), ("WalkWith_applyW", 2), ("WalkWith_packW", 2)):
    prefix = f"Yuta_Admission_{rule}___redArg"
    workers = [body for name, body in functions.items() if prefix in name]
    assert workers and sum(body.count("lean_alloc_closure(") for body in workers) == closures, rule
    for marker in ("Decision_Total_Via_seq", "Yuta_Admission_Sparse_den", "Yuta_Admission_paidPair"):
        assert all(marker not in body for body in workers), (rule, marker)

# The inlined typing premise measures the routes, rows and branches once.
# Only the demand closure is allocated, with no continuation for elimAt
# and no repeat of either length check when the demand is forced.
elim, = (body for name, body in functions.items() if name.endswith("Yuta_Admission_elimW___redArg"))
# Lean may inline elimAt. In that case the single call to methods
# is the boundary at which the branches are checked.
branch_check, = re.findall(r"Yuta_Typing_(?:elimAt|methods)___redArg\(", elim)
assert elim.count("Yuta_Typing_Sig_find(") == 1
assert elim.count("List_length") == 3 and elim.count("lean_alloc_closure(") == 1
assert elim.index(branch_check) < elim.index("lean_alloc_closure(")
for name, body in functions.items():
    if "Yuta_Admission_elimW___redArg___lam" in name:
        assert "List_length" not in body and "Yuta_Typing_Sig_find(" not in body
for path in (check, cached, emit):
    assert re.search(r"\blp_yuta_Yuta_Typing_(?:elimAt|methods)(?:___\w+)?\(", path)
    assert not re.search(r"\blp_yuta_Yuta_Typing_elimAnswer(?:___\w+)?\b", path)
    assert "Yuta_Typing_Conversion_kernel" not in path and "v_cv_" not in path
    assert "WalkWith_descend_real" not in path
    assert "Yuta_Admission_appW" not in path
    # The inductive graph is proof-only. Selecting a demand is inlined.
    assert "WalkWith_descend_Graph" not in path
    assert "Yuta_Admission_Demand_input" not in path
    # Premise scheduling must inline, including the continuation for a binder.
    # Formation may share a constant for erased output. Reject surviving
    # calls or function pointers for the scheduler and eager normalization.
    for marker in ("Yuta_Admission_WalkWith_formation", "Yuta_Admission_Known_bindPair",
                   "Yuta_Typing_Answer_withHead", "Yuta_Typing_settle"):
        assert not re.search(marker + r"(?:___redArg)?(?:___boxed)?[(,]", path), marker
    for helper in ("siblings", "siblings3", "binder", "domain"):
        assert f"Yuta_Admission_WalkWith_{helper}_" not in path, helper

# The continuation receives the shape from inference. Do not rerun
# head/normalization for demand, or dispatch through a query interpreter.
for path in (check, cached, emit):
    # The usage algebra and proof projections must inline away. A visible redex is selected
    # by the syntax match itself, without calling a second classifier.
    for marker in ("Yuta_Typing_Claim", "Yuta_Typing_Derivation", "Yuta_Typing_Origin", "Yuta_Typing_Answer_fromRule",
                   "Yuta_Typing_Answer_byRule", "Yuta_Typing_inferType",
                   "WalkWith_inferStep", "Yuta_Admission_IsLambda",
                   "Yuta_Admission_Demand_", "Yuta_Admission_Walk_derived",
                   "Yuta_Typing_headR", "Yuta_Typing_normalR", "Yuta_Typing_applyWith", "Yuta_Typing_packAt",
                   "Via_withWitness", "Good_issueWith", "DAG_inject", "Walk_annotation", "Checked_withType", "Yuta_Admission_Judgment"):
        assert marker not in path, marker

# The two projections of the same checked term must stay independent.
# Conversion runs once without forcing the usage, and resolving the demand
# forces it once without repeating conversion.
typed = reachable("Yuta_Admission_WalkWith_Checked_withType")
used = reachable("Yuta_Admission_WalkWith_Checked_resolve")
assert len(re.findall(r"Yuta_Typing_against(?:___redArg)?\(", typed)) == 1
assert "Yuta_Typing_against" not in used
assert "lean_apply_1(v_use_" not in typed and used.count("lean_apply_1(v_use_") == 1

# A variable filling a hole already has a type and a one-slot demand.
fill = reachable("Yuta_Admission_Linked_fill")
assert "Yuta_Admission_saveBody" in fill and "Surface_Machine_Direct_slot" in fill
for marker in ("Yuta_Admission_linkCode", "WalkWith_descend", "Yuta_Admission_sharedWalk"):
    assert marker not in fill, f"linked variable checked again: {marker}"

# Link already checked declarations without entering the expression checker.
# Only the replacement in install should reach the emitting step.
link = reachable("Yuta_Admission_linkStored")
resume = reachable("Yuta_Admission_Linked_resume")
install = reachable("Yuta_Admission_Module_install")
recheck = reachable("Yuta_Admission_Extends_recheck")
assert "Yuta_Admission_freeAt" in recheck
assert "Yuta_Admission_Linked_resume" in install
assert "Yuta_Admission_step" in install
assert "Yuta_Admission_Linked_fill" in link and "Yuta_Admission_Linked_retain" in link
assert "Yuta_Admission_Saved_rename" in resume
kernel = (ir / "Surface_Kernel.c").read_text()
assert re.search(r" = \w*_Yuta_Admission_linkStored(?:___redArg)?\(", kernel)
for marker in ("Yuta_Admission_Saved_rename", "Yuta_Admission_Item_rename", "Yuta_Admission_Sparse_reindex",
               "Machine_Code_relocate", "Machine_Code_rename", "Yuta_Admission_EntryCode_fragment"):
    assert marker not in link, f"whole module moved or forced: {marker}"
# Lean shares the specialized conversion test across callers. Its name
# records the first caller (walkBoth) even when linking just compares types.
# Strip only that suffix after tracing all references, including its body.
def without_conversion_site(path):
    return re.sub(r"(Yuta_Typing_against)___at___\w+", r"\1", path)


assert "WalkWith_walkBoth" in without_conversion_site(emit)
link, resume, recheck = map(without_conversion_site, (link, resume, recheck))
for marker in ("Yuta_Admission_itemR", "Yuta_Admission_termR", "WalkWith_descend", "Yuta_Admission_sharedWalk",
               "Yuta_Admission_step", "WalkWith_walkBoth", "Yuta_Admission_linkCode"):
    assert marker not in link, f"whole module checked again: {marker}"
    assert marker not in resume, f"client checked again: {marker}"
    assert marker not in recheck, f"recheck traverses the expression: {marker}"

# Instruction witnesses must be erased, including in the emitting projection.
slot = (ir / "Kernel_SlotCode.c").read_text()
for marker in ("_Generates_", "_GeneratesFields_", "_Emits_", "_EmitFields_"):
    assert marker not in slot + source, marker

# No second traversal to recover typing or reconstruct the scope in the loader.
loader = (ir / "Surface_Direct.c").read_text()
assert "WalkWith_walkBoth" in loader
for marker in ("Yuta_Admission_scope", "Yuta_Admission_termR"):
    assert not re.search(r" = \w*_" + marker + r"(?:___redArg)?\(", loader), marker

# The budget gate consumes a single demand and leaves the code delayed.
gate = reachable("Yuta_Admission_WalkWith_Visit_issue")
assert gate.count("lean_apply_1(v_use_") == 1
assert "Yuta_Admission_budgetR" in gate
assert "lean_thunk_get" not in gate
assert "WalkWith_Visit_issue" not in check + cached
# The unannotated gate is inlined into Direct.issue. A single Sparse.den
# closure feeds budgetR. There is no intermediate (cost, builder) pair.
issued = re.search(r"^LEAN_EXPORT [^\n]*Direct_issue___redArg\([^\n]*\)\{\n"
                   r"(.*?)(?=^LEAN_EXPORT |^static )", loader, re.M | re.S).group(1)
assert issued.count("lean_apply_1(v_use_") == issued.count("Yuta_Admission_budgetR(") == 1
assert issued.count("lean_alloc_closure(") == 1 and "Yuta_Admission_Sparse_den" in issued
for marker in ("lean_thunk_get", "lean_alloc_ctor(0, 2,", "WalkWith_Visit_issue", "Good_issueWith", "WalkWith_Checked_resolve"):
    assert marker not in issued, f"unexpected {marker} in unannotated gate"
# Ordinary execution does not request the optional ownership projection.
for marker in ("Yuta_Admission_Scope_consume", "Yuta_Admission_Issued_remaining"):
    assert marker not in gate + loader + check + cached, marker
