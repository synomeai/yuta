import K98
open Yuta.K98 Yuta.K7 Yuta.Mixed

def carrier : Term n := .pi .many .linear (.univ 0) (.univ 0)
def ctx (mode : Nat → Mode) : (n : Nat) → Ctx n
  | 0 => .nil
  | n+1 => .bind (ctx mode n) (mode n) carrier

-- Compare with exhaustive pairing followed by the identical exact K7 boundary.
def measurePairs (label : String) (mode : Nat → Mode) (n : Nat) : IO Unit := do
  let Γ := ctx mode n
  let g : PairGoal n := ⟨.linear,.linear,carrier,carrier⟩
  let ts := List.ofFn (fun i : Fin n => Term.var i)
  let full := ts.flatMap fun x => ts.map (Term.pack g.ty x)
  let start ← IO.monoMsNow
  let expected := full.filter (executable Γ)
  let exhaustive ← IO.monoMsNow
  let result := solve Γ g ts ts
  let done ← IO.monoMsNow
  let first := ts.filter fun x =>
    match probe Γ g.left x with
    | none => false
    | some s => room Γ s && ready (layout Γ) g.b s.plan
  let pre := candidates Γ g ts ts
  unless expected == result && pre == expected do
    throw (IO.userError "candidate mismatch")
  IO.println s!"{label},{n},{full.length},{first.length * n},{pre.length},{result.length},{exhaustive - start},{done - exhaustive}"

def main : IO Unit := do
  IO.println "profile,n,pairs,right_probes,rechecks,solutions,exhaustive_ms,solve_ms"
  for n in [2,4,8,12,16] do
    measurePairs "one-live" (fun i => if i == 0 then .reuse else .ghostReuse) n
    measurePairs "reuse" (fun _ => .reuse) n
    measurePairs "linear" (fun _ => .linear) n
