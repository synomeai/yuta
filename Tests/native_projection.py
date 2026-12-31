"""After lake build yuta Yuta.Surface.Observation, check the direct CLI and the explicit Code projection."""
from pathlib import Path
import re

ir = Path(__file__).resolve().parents[1] / ".lake/build/ir/Yuta"
# The CLI consumes the certified core directly. Only the editor needs
# to append world steps and retain a session for the next check.
main = (ir / "Surface/Main.c").read_text()
for marker in ("Surface_Recheck_reconnect", "Surface_certify", "CheckedWorld_runParsed"):
    assert marker in main, f"missing CLI projection: {marker}"
for marker in ("Surface_Recheck_ordinary", "Surface_Recheck_verify", "Surface_Recheck_Session_checked"):
    assert marker not in main, f"unexpected editor session in CLI: {marker}"

modules = ["Kernel/Walk", "Kernel/SlotCode"]
modules += ["Surface/" + name for name in (
    "Link", "Direct", "Observation", "Kernel", "Machine", "Native", "NativePlan", "NativeRun")]
source = "\n".join((ir / (m + ".c")).read_text() for m in modules)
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

cli = reachable("Surface_Kernel_runView")
for marker in ("Kernel_compileCall", "Kernel_prepareCall", "Kernel_directAt", "Native_execute",
               "Native_Fragment_build", "Direct_foldEntries", "Native_eval", "Native_dispatch", "Native_ignores", "Machine_viewAt"):
    assert marker in cli, f"missing direct path: {marker}"

# Stored declarations are checked before the call. Neither entry should
# invoke the optional syntax projection when selecting its executable plan.
saved = reachable("Yuta_Admission_saveBody")
assert "Direct_Output_emit" in saved and "Direct_Output_emit" in cli

observe = reachable("Surface_Kernel_observe")
assert "Native_execute" in observe and "Machine_observeAt" in observe
assert "Yuta_Admission_checkedOutput" in cli
direct = cli + saved + observe + "".join(map(reachable, rules))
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
for marker in ("Kernel_Call_program", "Native_reify", "Native_instructions",
               "Direct_evalProgram", "Machine_evalWith"):
    assert marker in reference, f"update generated C marker: {marker}"
    assert marker not in direct, f"instruction path in direct execution: {marker}"

for marker in ("Kernel_executeCall", "Kernel_executeAt", "Direct_Output_code",
               "Native_Fragment_code", "Native_model", "Native_pack", "Native_table", "Native_skips", "Native_link", "Native_save"):
    assert marker not in direct, f"unexpected reference in direct execution: {marker}"
