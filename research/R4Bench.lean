import research.Workload

open Yuta Yuta.Pilot Yuta.Pilot.Checker Cost

namespace Bench
def idx : Binder := ⟨.erase,.unrestricted,{}⟩
def small : Code := .sort (.type 0)
def alias (a : Code) : Code := .app (.lam .unrestricted idx small (.var 0)) a

-- An alias of depth n, appearing once at a live binder.
def deepAlias (n : Nat) (convert : Bool) : Code :=
  let ty := (List.range n).foldl (fun a _ => alias a) .nat
  let body := if convert then Code.app (.lam .unrestricted lin .nat (.var 0)) (.var 0)
              else Code.var 0
  .lam .unrestricted lin ty body

-- Same number of nodes, applications, and lookup distances. Switch only
-- the innermost definition of I. Types in the outer context are reused.
def reuse (n depth : Nat) (convert : Bool) : Code :=
  let inner := if convert then {idx with usage := Usage.linear} else idx
  let wrap := fun a => (List.range depth).foldl (fun t _ => alias t) a
  let a := wrap (alias .nat)
  let b := wrap (.app (.lam .unrestricted inner small (.var 0)) .nat)
  let body := (List.range n).foldl (fun t _ => Code.app (.var 1) t) (.var 0)
  .lam .unrestricted live (.pi .unrestricted lin a b) (.lam .unrestricted lin b body)

def size : Expr → Nat
  | .var _ | .const _ | .sort _ => 1
  | .lam _ a b | .pi _ _ a b | .sigma _ _ a b | .app a b | .unpack a b
  | .letE _ a b => 1 + size a + size b
  | .pair a x y => 1 + size a + size x + size y

local instance : Inhabited Code := ⟨.nat⟩

def input (kind : String) (n : Nat) : Code :=
  match kind with
  | "same" => reuse n 7 false
  | "diff" => reuse n 7 true
  | "wideSame" => reuse n n false
  | "wideDiff" => reuse n n true
  | "nested" => nested n
  | "batch" => batch n
  | "linear" => linear n false
  | "reverse" => linear n true
  | "alias" => deepAlias n false
  | "cross" => deepAlias n true
  | _ => panic! "unknown workload"

@[noinline] def run (engine : String) (fuel : Nat) (c : Code) : Result (Expr × Option Expr) :=
  match engine with
  | "exact" => project fuel c
  | "elab" => (Elab.check fuel c).map fun a => (a.ty, a.output.map Subtype.val)
  | "conv" => R4.Check.project fuel c
  | _ => .error .unbound

-- Use a fresh timed call each iteration, keeping the result observable.
@[noinline] def timed (engine : String) (fuel : Nat) (c : Code) : IO Nat := do
  let start ← IO.monoNanosNow
  match run engine fuel c with
  | .ok (_,some _) => return (← IO.monoNanosNow) - start
  | _ => throw <| IO.userError "unexpected outcome"

end Bench
open Bench
def main (args : List String) : IO Unit := do
  let [engine,kind,sn,reps] := args | throw <| IO.userError "engine workload n repeats"
  let n := sn.toNat!
  let fuel := 2*n+64
  let c := input kind n
  if engine == "compare" then
    let .ok (_,some a) := run "elab" fuel c | throw <| IO.userError "elab rejected"
    let .ok (_,some b) := run "conv" fuel c | throw <| IO.userError "conv rejected"
    unless a == b do throw <| IO.userError "projection mismatch"
    match run "exact" fuel c, reps with
    | .ok (_,some v), "accept" => unless a == v do throw <| IO.userError "exact differs"
    | .error .mismatch, "reject" => pure ()
    | _, _ => throw <| IO.userError s!"unexpected exact outcome {kind} {n}"
    return
  let .ok (ty,some out) := run engine fuel c | throw <| IO.userError s!"rejected {engine} {kind} {n}"
  let mut samples := #[]
  for _ in [:reps.toNat!] do
    samples := samples.push (← timed engine fuel c)
  let sorted := samples.qsort (· < ·)
  IO.println s!"{engine},{kind},{n},{size (raw c)},{size ty},{size out},{sorted[sorted.size/2]!}"
