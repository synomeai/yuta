"""After lake build yuta Yuta.Surface_Observation Tests.NativeRun, check the direct CLI and the explicit Code projection."""
from pathlib import Path
import re

ir = Path(__file__).resolve().parents[1] / ".lake/build/ir/Yuta"
# The CLI consumes the certified core directly. Only the editor needs
# to append world steps and retain a session for the next check.
main = (ir / "Surface_Main.c").read_text()
for marker in ("Surface_Recheck_reconnect", "Surface_certify", "CheckedWorld_runParsed"):
    assert marker in main, f"missing CLI projection: {marker}"
for marker in ("Surface_Recheck_resume", "Surface_Recheck_Session_checked"):
    assert marker not in main, f"unexpected editor session in CLI: {marker}"

modules = ["Kernel_Walk", "Kernel_SlotCode"]
modules += ["Surface_" + name for name in (
    "Approval", "Link", "Direct", "Observation", "Kernel", "Machine", "Emission")]
modules += ["Ownership_" + name for name in (
    "Observation", "JointInitial", "ClosureRoute", "ClosureEntry", "JointClosure", "DirectWork")]
files = [ir / (m + ".c") for m in modules]
files += [ir.parent / "Tests" / (name + ".c") for name in ("Native", "NativeRun")]
source = "\n".join(f.read_text() for f in files)
functions = dict(re.findall(
    r"^(?:LEAN_EXPORT |static )?\w+\*? (\w+)\([^\n]*\)\{\n"
    r"(.*?)(?=^(?:LEAN_EXPORT |static )|\Z)", source, re.M | re.S))
# The step passed to foldEntries is a static closure in the generated loader.
functions.update(re.findall(
    r"^static const lean_closure_object (\w+)_value = .*?\.m_fun = \(void\*\)(\w+)",
    source, re.M))
rules = tuple("Machine_Direct_" + r for r in (
    "slot", "absent", "lam", "redex", "app", "pack", "unpack", "node", "elim"))


def reachable(entry):
    pending = [name for name in functions if name.endswith(entry)]
    assert len(pending) == 1, (entry, pending)
    seen = {}
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        body = functions[name]
        seen[name] = body
        pending.extend(ref for ref in re.findall(r"\b\w+\b", body) if ref in functions)
    return "\n".join(seen.values())


# No hidden syntax closure is needed at the root or in any premise.
for rule in rules:
    assert "lean_mk_thunk(" not in reachable(rule), f"thunk in {rule}"
emit = reachable("Machine_Direct_Output_emit")
assert "lean_mk_thunk(" not in emit and "lean_apply_1(" in emit

prepare = reachable("Surface_Kernel_prepareCall")
assert "Direct_checked" in prepare and "WalkWith_walkBoth" in prepare
assert "Direct_Output_emit" not in prepare and "lean_thunk_get_own(v_emit_" not in prepare

# The annotation is checked first. Only executable calls request a builder
# for the body. Each projection pays the budget exactly once, without
# saving a thunk to recover the placed term or calling a second checker.
for entry in ("Yuta_Admission_termR", "Yuta_Admission_checkedOutput", "Machine_Direct_checked"):
    [body] = [body for name, body in functions.items() if name.endswith(entry + "___redArg")]
    calls = re.findall(r"Yuta_Admission_sharedWalk(Both)?___redArg\(", body)
    assert calls == ["", "Both" if entry == "Machine_Direct_checked" else ""], (entry, calls)
    assert body.count("lean_apply_1(v_use_") == 2 and body.count("Yuta_Admission_budgetR(") == 1, entry
    for marker in ("lean_mk_thunk(", "lean_thunk_get", "Machine_Direct_issue", "Yuta_Admission_checkTerm"):
        assert marker not in body, (entry, marker)

# Keep the compiled entries on the path covered by World.runWith_safe.
for entry in ("Surface_CheckedWorld_runParsed", "Surface_World_run"):
    path = reachable(entry)
    for marker in ("World_runWith", "Kernel_runView", "World_readView", "World_print"):
        assert marker in path, f"{entry} bypasses {marker}"

cli = reachable("Surface_Kernel_runView")
for marker in ("Kernel_compileCall", "Kernel_prepareCall", "Kernel_checkedScope",
               "IssuedRun_observeOwned", "IssuedRun_runClosed", "IssuedRun_heapView",
               "Direct_foldEntries"):
    assert marker in cli, f"missing owned path: {marker}"
for marker in ("Kernel_directAt", "Native_execute", "Native_eval", "Native_dispatch", "Machine_viewAt",
               "Driver_bounded", "Yuta_Memory_", "Closure_executeIn"):
    assert marker not in cli, f"second evaluator in owned path: {marker}"

# The same worker returns the value and the array measured before trimming.
# The specification of intermediate sizes must be erased.
raw = reachable("IssuedRun_Route_raw")
[worker] = [body for name, body in functions.items()
            if "IssuedRun_Route_raw" in name and "Worker_direct" in body]
assert worker.count("Worker_direct") == worker.count("lean_array_get_size(") == 1
# Partially applying these combinators captures a second plan and pins
# the input heap across recursion, forcing a copy on the next allocation.
for marker in ("Driver_chain___boxed", "Driver_ask___boxed", "Driver_Plan_",
               "Driver_bounded", "Driver_visits", "Yuta_Memory_"):
    assert marker not in raw, f"proof machinery retained by the worker: {marker}"
[trim] = [body for name, body in functions.items()
          if "IssuedRun_executeAt" in name and "IssuedRun_Route_raw" in body]
assert "lean_inc_ref(v_s_" not in trim.split("IssuedRun_Route_raw")[0]
[closed] = [body for name, body in functions.items() if name.endswith("IssuedRun_runClosed___redArg")]
assert closed.count("lean_apply_1(") == 1

# Stored declarations are checked before the call. Neither entry should
# invoke the optional syntax projection when selecting its executable plan.
saved = reachable("Yuta_Admission_saveBody")
assert "Direct_Output_emit" in saved

observe = reachable("Surface_Kernel_observe")
# Diagnostics intentionally use the reference loader. It must stay off the CLI path.
for marker in ("Machine_loadAt", "Direct_evalProgram", "Machine_viewAt"):
    assert marker in observe, f"missing diagnostic step: {marker}"
for marker in ("Kernel_directAt", "Native_execute", "Native_eval", "Native_dispatch"):
    assert marker not in observe, f"old evaluator in diagnostics: {marker}"
assert "Yuta_Admission_checkedOutput" in cli
direct = cli + saved + "".join(map(reachable, rules))
reference = reachable("Surface_Kernel_executeAt")
# Both projections inline Direct.environment. The compiler names its
# shared list test and fold after the first caller. Keep checking the
# bodies of both helpers and every actual call to evalProgram.
direct = re.sub(r"(List_elem|Direct_foldEntries)___at___00Surface_Machine_Direct_evalProgram_spec__\d+",
                r"\1", direct)
for entry in ("Native_eval", "Native_dispatch", "Native_ignores"):
    worker = reachable(entry)
    for marker in ("lean_alloc_closure(", "lean_array_", "Native_fixed(", "Native_values"):
        assert marker not in worker, f"unexpected {marker} in {entry}"
for marker in ("Kernel_Call_program", "Emission_reify", "Emission_instructions",
               "Direct_evalProgram", "Machine_evalWith"):
    assert marker in reference, f"update generated C marker: {marker}"
    assert marker not in direct, f"instruction path in direct execution: {marker}"

for marker in ("Kernel_executeCall", "Kernel_executeAt", "Direct_Output_code",
               "Emission_Fragment_code", "Emission_model", "Native_pack", "Native_table", "Native_skips", "Native_link", "Native_save"):
    assert marker not in direct, f"unexpected reference in direct execution: {marker}"
