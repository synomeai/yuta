import research.K76Interaction
import research.ExecutionReview.Observation

namespace ExecutionReview.History
open Research.K76
variable {I : Type} {J : Interface I} {S V : I → Type} {E Z : Type}

-- Record successful steps even if a later handler step is undefined.
-- This is a finite diagnostic semantics, not a model of divergence.
abbrev Report (E Z : Type) := List E × Option Z

def forget (r : Report E Z) : Option (List E × Z) :=
  r.2.map fun z => (r.1,z)

def execute (h : Handler J S V E Z) {i : I} : Comp J V i → S i → Report E Z
  | .ret v, s => ([],some (h.finish v s))
  | .ask c k, s => match h.step c s with
    | none => ([],none)
    | some ⟨r,e,t⟩ => prepend e (execute h (k r) t)

theorem project (h : Handler J S V E Z) {i} (x : Comp J V i) (s : S i) :
    forget (execute h x s) = run h x s := by
  induction x with
  | ret => rfl
  | ask c k ih =>
    simp only [execute,run]
    cases h.step c s with
    | none => rfl
    | some z =>
      obtain ⟨r,e,t⟩ := z
      simp only [← ih]
      cases execute h (k r) t with
      | mk es result => cases result <;> rfl

def io : Interface Unit where
  Cmd _ := Bool
  Reply _ := Unit
  next _ _ := ()

def handler : Handler io (fun _ => Unit) (fun _ => Unit) Unit Unit where
  step := fun (c : Bool) _ => if c then some ⟨(),(),()⟩ else none
  finish := fun _ _ => ()

abbrev Job := Comp io (fun _ => Unit) ()
def fail : Job := .ask false fun _ => .ret ()
def writeFail : Job := .ask true fun _ => fail

theorem cannotRestore :
    ¬ Observation.Adequate (fun j : Job => run handler j ())
        (fun j p => p = execute handler j ()) := by
  rw [Observation.exact]
  intro h
  have e := h fail writeFail rfl
  have wrong : ([] : List Unit) = [()] := congrArg Prod.fst e
  contradiction
end ExecutionReview.History
