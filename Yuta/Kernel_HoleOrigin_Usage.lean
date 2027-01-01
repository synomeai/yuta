import Yuta.Kernel_HoleOrigin_Open
import Yuta.Kernel_CoGeneration_Ports

namespace HoleOrigin
open CoGeneration
variable {I : Type} {S : Sig I} {X Y : I → Type} {i : I}

/-- Counts follow the actual traversal, including repeated visits. -/
abbrev Order (S : Sig I) := ∀ i a, List (S.Pos i a)

variable (o : Order S)
def requests (t : Part S X i) : List (Sigma X) :=
  extend (S := S) (A := fun _ => List (Sigma X))
    (fun j a k => (o j a).flatMap k) (fun j x => [⟨j,x⟩]) i t

theorem support (cover : ∀ i a p, p ∈ o i a) (t : Part S X i) (j : I) (x : X j) :
    (⟨j,x⟩ : Sigma X) ∈ requests o t ↔ Uses t j x := by
  induction t with
  | stop y => rw [stopUses]; simp [requests,extend,eq_comm]
  | step a k ih =>
    change _ ∈ (o _ a).flatMap (fun p => requests o (k p)) ↔ _
    simp only [List.mem_flatMap,cover,true_and,ih,stepUses]

/-- Label each premise with its position. Missing even one visit then
loses a used name. Distinctness of visits plays no role in support. -/
theorem support_iff :
    (∀ {X : I → Type} {i} (t : Part S X i) j x, (⟨j,x⟩ : Sigma X) ∈ requests o t ↔ Uses t j x) ↔
    ∀ i a p, p ∈ o i a := by
  refine ⟨?_,fun cover => support o cover⟩
  intro h i a p
  let X := fun _ : I => S.Pos i a
  let k : ∀ q, Part S X (S.next i a q) := fun q => .stop q
  have hit := (h (.step a k) (S.next i a p) p).mpr
    ((stepUses ..).mpr ⟨p,(stopUses ..).mpr rfl⟩)
  change _ ∈ (o i a).flatMap (fun q => [(⟨S.next i a q,q⟩ : Sigma X)]) at hit
  obtain ⟨q,hq,e⟩ := List.mem_flatMap.mp hit
  have eq : p = q := congrArg (fun z : Sigma X => (z.2 : S.Pos i a)) (List.mem_singleton.mp e)
  exact eq.symm ▸ hq

theorem flatten (f : ∀ j, X j → Part S Y j) (t : Part S X i) :
    requests o (graft f i t) =
      (requests o t).flatMap (fun z => requests o (f z.1 z.2)) := by
  induction t with
  | stop => simp [requests,graft,extend]
  | step a k ih =>
    change (o _ a).flatMap (fun p => requests o (graft f _ (k p))) =
      ((o _ a).flatMap (fun p => requests o (k p))).flatMap _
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
