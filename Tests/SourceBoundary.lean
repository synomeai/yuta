import Lean
import Yuta.Surface.Main

/- The CLI can resolve declarations and run kernel terms without loading
the independent source interpreter or its simulation proofs. -/
open Lean in
run_elab do
  let env ← getEnv
  for n in [`Surface.Meaning.body, `Surface.World.run] do
    unless env.contains n do
      throwError "missing production declaration {n}"
  for n in [`Surface.Meaning.Val, `Surface.Meaning.evalAt, `Surface.Meaning.applyAt,
            `Surface.Meaning.Runs, `Surface.Reread.At, `Surface.Reread.Preserves] do
    if env.contains n then
      throwError "test-only source semantics leaked into the CLI through {n}"
