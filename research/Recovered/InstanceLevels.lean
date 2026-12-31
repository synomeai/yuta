import Yuta.Kernel.Substitution
import Yuta.Kernel.Terms

/-! The position of an old declaration in a growing table is absolute.
Its expanded value uses relative indices into the still open part. -/
namespace Research.InstanceLevels
open Yuta.Admission Yuta.Term Yuta.Metatheory

def value (xs : List Item) (level : Nat) : Expr :=
  (scope xs).sub (xs.length - 1 - level)

/-- All old relative positions move past the new entries. Only new holes
change the depth of the expanded term. No typing premise is required. -/
theorem extend (xs ys : List Item) (i : Nat) :
    (scope (ys ++ xs)).sub (i + ys.length) =
    lift (ys.countP (fun y => y.body.isNone)) ((scope xs).sub i) := by
  induction ys with
  | nil => simp [lift_zero]
  | cons y ys ih =>
    rw [List.cons_append, List.length_cons, ← Nat.add_assoc, scope, Scope.add,
      List.countP_cons]
    cases e : y.body with
    | none =>
      change lift 1 ((scope (ys ++ xs)).sub (i + ys.length)) = _
      rw [ih, lift_add]
      simp
    | some t =>
      change (scope (ys ++ xs)).sub (i + ys.length) = _
      simp [ih]

theorem atLevel {xs : List Item} {l : Nat} (old : l < xs.length) (ys : List Item) :
    value (ys ++ xs) l =
      lift (ys.countP (fun y => y.body.isNone)) (value xs l) := by
  unfold value
  rw [List.length_append, show ys.length + xs.length - 1 - l =
    xs.length - 1 - l + ys.length by omega]
  exact extend xs ys _

/-- Even when both lists are built and their old level is valid,
literal equality of values fails. -/
theorem openTwice (D : Fams) :
    let x : Item := ⟨.index, .univ 0, none⟩
    Built D [x,x] ∧ value [x] 0 = .var 0 ∧ value [x,x] 0 = .var 1 ∧
      value [x,x] 0 ≠ value [x] 0 := by
  have ok (S : Scope) : ItemOK D S ⟨.index, .univ 0, none⟩ :=
    ⟨⟨1,.univ⟩,⟨_,.useUniv⟩,by simp⟩
  have eq : value [⟨.index, .univ 0, none⟩,⟨.index, .univ 0, none⟩] 0 = .var 1 := by
    change lift 1 (.var 0) = _
    simp [lift,mapVars]
  exact ⟨.cons (.cons .nil (ok _)) (ok _),rfl,eq,by rw [eq]; change Expr.var 1 ≠ .var 0; simp⟩

#print axioms atLevel
#print axioms openTwice
end Research.InstanceLevels
