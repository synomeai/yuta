import research.UKModel.Lower

namespace UKModel.Lower
open UK2 UK2.Expr

-- The index is the receiver's exact goal. A conditional proof can only
-- appear here after its antecedents have actually been discharged.
structure Receipt (w : World) (name : String) where
  ty : Expr
  required : w.goals.lookup name = some ty
  solution : Solution w.d ⟨[],ty⟩
  normalized : Replay w.d ty solution.val

def receipt (w : World) (name : String) (t : Expr) : E (Receipt w name) := do
  match h : w.goals.lookup name with
  | none => throw s!"unknown goal {name}"
  | some a =>
    let s ← UK35.solvePart w.d ⟨[],a⟩ t
    return ⟨a,h,s,← context "replay" (replay w.d a s.val 512)⟩

theorem Receipt.sound {w : World} {name : String} (x : Receipt w name) :
    w.goals.lookup name = some x.ty ∧ w.d.audit true = .ok () ∧
    UK3.Judges w.d [] x.solution.val x.ty ∧
    ∃ u, UK3.Spends w.d [] x.solution.val u ∧ UK3.InBudget (resources w.d []) u := by
  obtain ⟨u,h,budget⟩ := UK3.inventory (UK2.checked x.solution)
  let p : UK35.Checked w.d [] ⟨x.ty,x.solution.val⟩ := ⟨u,h⟩
  exact ⟨x.required,p.sound.1,p.sound.2.1,u,p.sound.2.2,budget⟩

def publicNames (i : YutaLang.Model.Input) := i.laws.map Prod.fst

-- Collect only public receipts, using the original complete list of laws.
-- An empty search result is an open obligation, never acceptance.
abbrev Covered (i : YutaLang.Model.Input) (w : World) :=
  (n : {n // n ∈ publicNames i}) → Receipt w n.val

def Receipt.part {w : World} {name : String} (r : Receipt w name) : Part :=
  ⟨r.ty,r.solution.val⟩

-- The producer must supply a receipt indexed by the exact requested name.
def collect (w : World) (get : (name : String) → E (Receipt w name)) (names : List String) :
    E ((n : {n // n ∈ names}) → Receipt w n.val) :=
  match names with
  | [] => .ok (fun n => False.elim (List.not_mem_nil n.property))
  | x::xs => do
    let head ← get x
    let rest ← collect w get xs
    return fun n => if h : n.val = x then h.symm ▸ head else
      rest ⟨n.val,(List.mem_cons.mp n.property).resolve_left h⟩

def complete (i : YutaLang.Model.Input) (candidates : Table) :
    E (Σ w : World, (_ : build i = .ok w) ×' Covered i w) := do
  match h : build i with
  | .error e => throw e
  | .ok w =>
    let get := fun name => do
      let some t := candidates.lookup name | throw s!"open goal {name}"
      receipt w name t
    return ⟨w,h,← collect w get (publicNames i)⟩

#print axioms Receipt.sound
end UKModel.Lower
