import Yuta.Kernel.Scope

/-! Declarative M0.2 fragment. No inference code or error handling.
    A demand records how many times each linear assumption is used.
    It does not specify an order of visits or an implementation data structure. -/
namespace Yuta

inductive Check.Position where
  | run | proof | index
  deriving DecidableEq, Repr

namespace Typing
open Check Expr

abbrev Context := List (Binder × Expr)
abbrev Demand := Nat → Nat
def zero : Demand := fun _ => 0
def add (u v : Demand) : Demand := fun i => u i + v i
def charge (b : Binder) (i : Nat) : Demand :=
  fun j => if b.usage = .linear ∧ i = j then 1 else 0

def Family : Expr → Prop
  | .sort _ => True
  | .pi _ _ _ t => Family t
  | _ => False

inductive Reusable : Expr → Prop where
  | nat : Reusable (.const "Nat")
  | sort : Reusable (.sort u)
  | fn : Reusable (.pi .unrestricted b a t)

def Admits (b : Binder) (a : Expr) (u : Universe) : Prop :=
  (b.phase = .exist → u ≠ .prop ∧ ¬ Family a) ∧
  (b.usage = .unrestricted → Reusable a)

def Access (p : Position) (b : Binder) : Prop :=
  (p = .run → b.phase ≠ .erase) ∧
  (b.usage = .linear → p ≠ .index ∧ (p = .proof → b.phase ≠ .exist))

def Argument (p : Position) (b : Binder) (a : Expr) (q : Position) : Prop :=
  ((p = .index ∨ Family a) ∧ q = .index) ∨
  (p ≠ .index ∧ ¬ Family a ∧
    ((b.phase = .erase ∧ q = .proof) ∨ (b.phase = .exist ∧ q = p)))

def next : Universe → Universe
  | .prop => .type 0
  | .type n => .type (n+1)

def product : Universe → Universe → Universe
  | _, .prop => .prop
  | .prop, .type j => .type j
  | .type i, .type j => .type (max i j)

/-- Context, position, expression, type, local linear demand. -/
inductive HasType : Context → Position → Expr → Expr → Demand → Prop where
  | sort : HasType c .index (.sort u) (.sort (next u)) zero
  | nat : HasType c .index (.const "Nat") (.sort (.type 0)) zero
  | var (entry : c[i]? = some (b,a)) (allowed : Access p b) :
      HasType c p (.var i) (rename (fun j => j + i + 1) a) (charge b i)
  | pi (domain : HasType c .index a (.sort u) zero)
      (binder : Admits b a u)
      (range : HasType ((b,a)::c) .index t (.sort v) zero)
      (proof : v = .prop → b.phase ≠ .exist ∧ k ≠ .linear) :
      HasType c .index (.pi k b a t) (.sort (product u v)) zero
  | lam (domain : HasType c .index a (.sort u) zero)
      (binder : Admits b a u)
      (term : HasType ((b,a)::c) p body t d)
      (formed : HasType c .index (.pi k b a t) (.sort v) zero)
      (paid : b.usage = .linear → d 0 = 1)
      (calls : k = Usage.unrestricted ↔ (fun i => d (i+1)) = zero) :
      HasType c p (.lam b a body) (.pi k b a t) (fun i => d (i+1))
  | app (fn : HasType c p f (.pi k b a t) d)
      (position : Argument p b a q) (arg : HasType c q x a e)
      (safe : b.usage = .unrestricted → e = zero) :
      HasType c p (.app f x) (instantiate t x) (add d e)

/-- Only closed judgments with an independently formed expected type are exported. -/
def Closed (p : Position) (e a : Expr) : Prop :=
  ∃ u, HasType [] .index a (.sort u) zero ∧
    (p = .run → u ≠ .prop ∧ ¬ Family a) ∧ HasType [] p e a zero


/-- Type-level references never consume linear assumptions. -/
theorem HasType.index_zero {c p e a d} (h : HasType c p e a d)
    (hp : p = .index) : d = zero := by
  induction h with
  | sort | nat | pi => rfl
  | var _ allowed =>
    funext j
    simp [charge, zero]
    exact fun h => ((allowed.2 h).1 hp).elim
  | lam _ _ _ _ _ _ _ ih _ =>
    rw [ih hp]
    rfl
  | app _ pos _ _ ihf ihx =>
    have hq := pos.resolve_right (fun h => h.1 hp)
    rw [ihf hp, ihx hq.2]
    rfl

private theorem add_support {d e : Demand} {i} (h : add d e i ≠ 0) :
    d i ≠ 0 ∨ e i ≠ 0 := by
  unfold add at h
  omega

/-- A positive demand points to a real linear binding, not merely to
    another assumption with the same type. -/
theorem HasType.support {c p e a d} (h : HasType c p e a d) :
    ∀ i, d i ≠ 0 → ∃ b t, c[i]? = some (b,t) ∧ b.usage = .linear := by
  induction h with
  | sort | nat | pi => simp [zero]
  | var entry _ =>
    intro j hj
    unfold charge at hj
    split at hj
    · rename_i he
      rw [← he.2]
      exact ⟨_, _, entry, he.1⟩
    · contradiction
  | lam _ _ _ _ _ _ _ ih _ =>
    intro i hi
    exact ih (i+1) hi
  | app _ _ _ _ ihf ihx =>
    intro i hi
    exact (add_support hi).elim (ihf i) (ihx i)

theorem HasType.in_scope {c p e a d} (h : HasType c p e a d) :
    inScope c.length e = true := by
  induction h with
  | sort | nat => rfl
  | var entry _ =>
    exact decide_eq_true (List.getElem?_eq_some_iff.mp entry).choose
  | pi _ _ _ _ ha ht | lam _ _ _ _ _ _ ha ht _ =>
    exact Bool.and_eq_true_iff.mpr ⟨ha, ht⟩
  | app _ _ _ _ hf hx => exact Bool.and_eq_true_iff.mpr ⟨hf, hx⟩

end Typing
end Yuta
