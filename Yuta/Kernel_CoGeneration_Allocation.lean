import Yuta.Kernel_CoGeneration_Execution

namespace CoGeneration
variable {I : Type} {S : Sig I}

abbrev Amount (_ : I) := Nat
def fits (b : Alg S Amount) : Law S Amount := fun i a r u => b i a u ≤ r

/-- Choose an allocation using exact subcosts, irrespective of slack. -/
def allocate (b : Alg S Amount) : ∀ i (t : Tree S i) (r : Nat),
    fold b i t ≤ r → Check (fits b) i t r
  | _, .node _ k, _, h =>
    ⟨fun p => fold b _ (k p),⟨fun p => allocate b _ (k p) _ (Nat.le_refl _),h⟩⟩

/-- Increasing the root budget never needs a new allocation below it. -/
theorem raiseBudget (b : Alg S Amount) {i} (t : Tree S i) {r s : Nat}
    (h : Nonempty (Check (fits b) i t r)) (le : r ≤ s) :
    Nonempty (Check (fits b) i t s) := by
  cases t
  obtain ⟨⟨u,k⟩⟩ := h
  exact ⟨⟨u,k.val,Nat.le_trans k.property le⟩⟩

/-- A fold computes the least feasible budget exactly when increasing
the cost of actual children cannot lower the parent cost. -/
theorem minimum (b : Alg S Amount) :
    (∀ i (t : Tree S i) r, Nonempty (Check (fits b) i t r) ↔ fold b i t ≤ r) ↔
    ∀ i a (k : ∀ p, Tree S (S.next i a p)) u,
      (∀ p, fold b _ (k p) ≤ u p) → fold b i (.node a k) ≤ b i a u := by
  constructor
  · intro exactCost i a k u h
    exact (exactCost ..).mp ⟨⟨u,fun p => allocate b _ (k p) _ (h p),Nat.le_refl _⟩⟩
  intro m i t r
  refine ⟨?_,fun h => ⟨allocate b i t r h⟩⟩
  induction t with
  | node a k ih =>
    rintro ⟨⟨u,h⟩⟩
    exact Nat.le_trans (m _ a k u (fun p => ih p (u p) ⟨h.val p⟩)) h.property

namespace Kernel

theorem mono : ∀ i a u v, (∀ p, u p ≤ v p) → charge i a u ≤ charge i a v := by
  intro i a u v h
  change Rule i at a
  cases a with
  | nil => exact Nat.le_refl _
  | ext | empty | var => exact h ()
  | push => exact Nat.succ_le_succ (h ())
  | cat | bind => exact Nat.add_le_add (h false) (h true)

theorem accepts (g : Ctx) (e : Expr) (n h : Nat) :
    Nonempty (Joint (fits charge) (.vec g e n) h) ↔
    ∃ r, infer g e = some (n,r) ∧ r ≤ h := by
  constructor
  · rintro ⟨p⟩
    let t := erase _ _ p
    exact ⟨_,sound _ t,((minimum charge).mpr (fun i a k => mono i a _) _ t h).mp ⟨recover _ _ p⟩⟩
  · rintro ⟨r,a,u⟩
    obtain ⟨t⟩ := build g e n r a
    have eq : infer g e = some (n,fold charge _ t) := sound _ t
    obtain rfl : r = fold charge _ t := (Prod.mk.inj (Option.some.inj (a.symm.trans eq))).2
    exact ⟨attach _ _ t _ (allocate charge _ t h u)⟩

def blank : Tree Kernel.S (.vec [] .empty 0) := .node (.empty []) (fun _ => context [])
def both : Tree Kernel.S (.vec [] (.cat .empty .empty) 0) :=
  .node (.cat [] .empty .empty 0 0) (fun | false => blank | true => blank)

def split (x y : Nat) (e : x+y ≤ 1) : Check (fits charge) _ both 1 :=
  ⟨(fun p : Bool => if p then y else x),⟨(fun
    | false => allocate charge _ blank x (Nat.zero_le _)
    | true => allocate charge _ blank y (Nat.zero_le _)),e⟩⟩

theorem twoSplits :
    ∃ u v : Joint (fits charge) (.vec [] (.cat .empty .empty) 0) 1,
      erase _ _ u = both ∧ erase _ _ v = both ∧ u ≠ v := by
  refine ⟨_,_,forget _ _ both _ (split 1 0 (by decide)),
    forget _ _ both _ (split 0 1 (by decide)),?_⟩
  intro e
  have a := (Tree.node.inj e).1
  have b := eq_of_heq (Choice.mk.inj a).2
  exact Nat.one_ne_zero (congrFun b false)
end Kernel
end CoGeneration
