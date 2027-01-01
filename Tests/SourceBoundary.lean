import Lean
import Yuta.Surface_Main

/- The CLI can resolve declarations and run kernel terms without loading
the independent source interpreter or its simulation proofs. -/
open Lean in
run_elab do
  let env ← getEnv
  for n in [`Surface.Meaning.body, `Surface.World.run, `Surface.Machine.Emission.Fragment.build] do
    unless env.contains n do
      throwError "missing production declaration {n}"
  for n in [`Surface.Machine.Native.values, `Surface.Machine.Native.fixed,
            `Surface.Machine.Native.execute, `Surface.Kernel.directAt,
            `Surface.Meaning.Val, `Surface.Meaning.evalAt, `Surface.Meaning.applyAt,
            `Surface.Meaning.Runs, `Surface.Reread.At, `Surface.Reread.Preserves] do
    if env.contains n then
      throwError "test-only declaration leaked into the CLI through {n}"

-- Compilation and open evaluation must accept precisely the same calls.
example (d : Surface.Kernel) (t a : Yuta.Term.Expr) :
    (d.compileCall t a).isSome = true ↔ d.checkedScope t a = some (d.module.scope.at_ (d.entry t)) := by
  simp only [d.compileCall_iff,d.checkedScope_iff,and_true]
