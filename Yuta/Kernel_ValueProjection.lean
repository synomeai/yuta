import Yuta.Kernel_Payload
import Yuta.Kernel_NormalizationReplay
import Yuta.Kernel_ReductionHypotheses
namespace Yuta.Observation
open Yuta.Term

def observe (d : Env) (a t : Expr) (fuel : Nat := 256) : E View := do
  let checked ← evaluate d ⟨[],a⟩ t fuel
  payload d fuel checked.term

theorem hidden (m : YutaUsage.Grant) (off : m.live = false) (x y : Expr) :
    visible m x = visible m y := by simp [visible,off]

-- For a common family of observations, transport and projection commute.
-- This never licenses dropping the input proof's linear obligations.
theorem moveView {A R : Type} {a b : A} (P : A → Type)
    (erase : ∀ i, P i → R) (p : Basis.Path a b) (x : P a) :
    erase b (Basis.move P p x) = erase a x := Basis.project P erase p x

-- Equality of runtime images for arbitrary field lists. The binder
-- sequence and alignment are fixed; only live fields need equal inputs.
abbrev Fields := List (YutaUsage.Grant × Expr)
inductive Agree : Fields → Fields → Prop where
  | nil : Agree [] []
  | cons {m : YutaUsage.Grant} {x y : Expr} {xs ys : Fields} :
    (m.live = true → x = y) → Agree xs ys → Agree ((m,x)::xs) ((m,y)::ys)

theorem erasedFields {xs ys : Fields} (h : Agree xs ys) : retained xs = retained ys := by
  induction h with
  | nil => rfl
  | @cons m x y xs ys e _ ih =>
    change visible m x ++ retained xs = visible m y ++ retained ys
    rw [ih]
    cases hm : m.live with
    | false => rw [hidden m hm x y]
    | true => rw [e hm]
end Yuta.Observation

namespace Yuta.Observation
open Yuta.Term YutaUsage
-- Connect the executable pre/post checks to the resource theorem. A
-- fixed contract (index, linear, erased) has equal lower and upper bounds.
theorem fixedSlot {d : Env} {q : Request} {t : Expr} (p : Reduction d q t)
    (i : Fin (resources d q.ctx).length)
    (fixed : let m := ((resources d q.ctx).get i).mode
             m.low = m.weight) :
    p.before.val i.val = p.after.val i.val := by
  apply Grade.ext
  intro c
  have a := (p.before.property i c).2
  have b := (p.after.property i c).1
  dsimp only at fixed
  rw [fixed] at b
  have f := Nat.le_trans a b
  have e := Nat.le_antisymm f (p.bound i c)
  generalize (p.before.val i.val).get c = x at e
  generalize (p.after.val i.val).get c = y at e
  cases x <;> cases y <;> first | rfl | contradiction

theorem silentSlot {d : Env} {q : Request} {t : Expr} (p : Reduction d q t)
    (i : Fin (resources d q.ctx).length) (off : (p.before.val i.val).get 1 = 0) :
    (p.after.val i.val).get 1 = 0 := by
  have h := p.bound i 1
  rw [off] at h
  generalize (p.after.val i.val).get 1 = x at *
  cases x <;> first | rfl | exact False.elim ((by decide : ¬ _) h)
end Yuta.Observation

namespace Yuta.Observation
open YutaUsage

-- Control-flow choice is distinct from simultaneous consumption.
theorem exclusive (x y : D) (ok : Fits (.linear) (x+y)) :
    (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by
  have one : ∀ a b : Q, rank (a+b) = 1 → (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by intro a b; cases a <;> cases b <;> decide
  have either (c : Fin 2) := one (x.get c) (y.get c)
    (Nat.le_antisymm (ok c).2 (ok c).1)
  have a := x.ordered 0 1 (by decide)
  have b := y.ordered 0 1 (by decide)
  rcases either 0 with ⟨x0,y0⟩|⟨x0,y0⟩ <;> rcases either 1 with ⟨x1,y1⟩|⟨x1,y1⟩
  · left
    constructor <;> apply Grade.ext <;> intro i <;> rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    exact x0
    exact x1
    exact y0
    exact y1
  · rw [y0,y1] at b; contradiction
  · rw [x0,x1] at a; contradiction
  · right
    constructor <;> apply Grade.ext <;> intro i <;> rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    exact x0
    exact x1
    exact y0
    exact y1
end Yuta.Observation
