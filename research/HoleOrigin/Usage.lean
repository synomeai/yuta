import research.HoleOrigin.Boundary
import research.CoGeneration.Ports

namespace HoleOrigin
open CoGeneration
variable {I : Type} {S : Sig I} {X Y : I → Type} {i : I}

/-- Extra scheduling data, used only for natural-number accounting.
Each premise is visited exactly once per activation. -/
structure Order (S : Sig I) where
  visit : ∀ i a, List (S.Pos i a)
  all : ∀ i a p, p ∈ visit i a
  once : ∀ i a, (visit i a).Nodup

variable (o : Order S)
def requests (t : Part S X i) : List (Sigma X) :=
  extend (S := S) (A := fun _ => List (Sigma X))
    (fun j a k => (o.visit j a).flatMap k) (fun j x => [⟨j,x⟩]) i t

theorem support (t : Part S X i) (j : I) (x : X j) :
    (⟨j,x⟩ : Sigma X) ∈ requests o t ↔ Uses t j x := by
  induction t with
  | stop y => rw [stopUses]; simp [requests,extend,eq_comm]
  | step a k ih =>
    change _ ∈ (o.visit _ a).flatMap (fun p => requests o (k p)) ↔ _
    simp only [List.mem_flatMap,o.all,true_and,ih,stepUses]

theorem flatten (f : ∀ j, X j → Part S Y j) (t : Part S X i) :
    requests o (graft f i t) =
      (requests o t).flatMap (fun z => requests o (f z.1 z.2)) := by
  induction t with
  | stop => simp [requests,graft,extend]
  | step a k ih =>
    change (o.visit _ a).flatMap (fun p => requests o (graft f _ (k p))) =
      ((o.visit _ a).flatMap (fun p => requests o (k p))).flatMap _
    simp only [ih,List.flatMap_assoc]

theorem charge (f : ∀ j, X j → Part S Y j) (t : Part S X i) (price : Sigma Y → Nat) :
    Wiring.bill price (requests o (graft f i t)) =
      Wiring.bill (fun z => Wiring.bill price (requests o (f z.1 z.2))) (requests o t) := by
  rw [flatten,Wiring.splice]

/-- When a grant pays once per occurrence, the load is the least
sufficient grant. This does not issue the grant itself. -/
theorem required [DecidableEq (Sigma Y)] (f : ∀ j, X j → Part S Y j)
    (t : Part S X i) (stock : Sigma Y → Nat) :
    Wiring.fits (requests o (graft f i t)) stock ↔
    ∀ y, Wiring.bill (fun z => Wiring.load (requests o (f z.1 z.2)) y)
      (requests o t) ≤ stock y := by
  simp only [Wiring.fits,Wiring.load,charge]

end HoleOrigin
