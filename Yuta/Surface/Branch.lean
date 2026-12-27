import Yuta.Surface.Meets
import Yuta.Surface.Looks

/-! The part of a comparison that can ask the caller for another case. -/
namespace Surface.Reread
open UK2 UK3
open _root_.Param (Sig Declared)
open OneContext.Moves (El Ty)

variable {s : Sig} {L : String → Prop} {θ : SigMap} {v : View} {c d : Case}
variable {p : Pos} {name : String} {body : Syn} {a t : Expr}

attribute [local irreducible] deep

/-- Comparison does its own case analysis. A request or a contradiction
that escapes the declaration must have been raised by the body. -/
theorem sameBodyError {hs e} (h : sameBody hs p name body a t v c = .error e) :
    (∃ m, e = .wrong m) ∨ check hs deep body a v c = .error e := by
  unfold sameBody at h
  rcases runError h with err | ⟨r,d,_,h⟩
  · exact .inr err
  rcases runError h with err | ⟨b,_,_,err⟩
  · exact .inl (equalAtLooks err)
  left
  split at err
  · cases err
  · exact ((Quiet.bind (B := fun _ _ _ => False) .read fun _ => (Quiet.settle _).bind fun _ =>
      Quiet.bind .read fun _ => (Quiet.settle _).bind fun _ => .wrong) _ _).2 _ err

#print axioms sameBodyError
end Surface.Reread
