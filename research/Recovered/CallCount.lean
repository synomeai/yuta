import Yuta.Surface.Machine

/-! A retained unused right-hand side can add a call without changing
the observed constructor. This concerns instruction trees, not the claim
that the current compiler emits both trees for a checked program. -/
namespace Research.CallCount
open Surface.Machine

-- Use the machine's evaluation order. This trace covers only the fragment
-- in the witness. The sole function with body "slot 0" is the supplied g.
private def traceCalls : Nat → List Value → Code → StateT Nat Option Value
  | 0, _, _ => failure
  | n+1, g, c =>
    Code.layer (traceCalls n) (fun _ _ _ _ => failure) .absent
      (fun env b => pure (.fn env b)) (fun k j vs => pure (.node k j vs))
      (fun _ _ _ _ => failure)
      (fun f arg => do
        let .fn env body := f | failure
        if body matches .slot 0 then modify (· + 1)
        traceCalls n (arg::env) body)
      (fun _ _ => failure) g c

private def program (key : String) (keep : Bool) : Code :=
  let v : Code := .node key 0 []
  .call (.fn (.call (.fn (.call (.slot 2) (.call (.slot 1) v)))
    (if keep then .call (.slot 0) v else .absent))) (.fn (.slot 0))

private def initial (key : String) : List Value := [.fn [] (.node key 0 [])]

theorem counts (key : String) (keep : Bool) :
    evalAt 8 (initial key) (program key keep) = .ok (.node key 0 []) ∧
    (traceCalls 8 (initial key) (program key keep)).run 0 =
      some (.node key 0 [], if keep then 2 else 1) := by
  cases keep <;> constructor <;> rfl

#print axioms counts
end Research.CallCount
