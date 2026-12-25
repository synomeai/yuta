import Yuta.Kernel.Typing

/-! Linear occurrences before and after single substitution. Count raw
    syntax, including annotations and erased fields, not runtime steps. -/
namespace Yuta.Typing
open Expr

private def liftWeight (w : Demand) : Demand
  | 0 => 0
  | i+1 => w i

private def weight (w : Demand) : Expr → Nat
  | .sort _ | .const _ => 0
  | .var i => w i
  | .pi _ _ a t | .sigma _ _ a t | .lam _ a t | .letE _ a t =>
    weight w a + weight (liftWeight w) t
  | .app f x => weight w f + weight w x
  | .pair a x y => weight w a + weight w x + weight w y
  | .unpack x t => weight w x + weight (liftWeight (liftWeight w)) t

private theorem lift_ren (w : Demand) (ρ : Ren) :
    liftWeight w ∘ upRen ρ = liftWeight (w ∘ ρ) := by
  funext i
  cases i <;> rfl

private theorem weight_rename (w : Demand) (ρ : Ren) (e : Expr) :
    weight w (rename ρ e) = weight (w ∘ ρ) e := by
  induction e generalizing w ρ <;> simp [weight, rename, *, lift_ren]

private theorem lift_sub (w : Demand) (σ : Sub) :
    weight (liftWeight w) ∘ upSub σ = liftWeight (weight w ∘ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [Function.comp_apply, upSub, weight_rename]
    rfl

private theorem weight_subst (w : Demand) (σ : Sub) (e : Expr) :
    weight w (subst σ e) = weight (weight w ∘ σ) e := by
  induction e generalizing w σ <;> simp [weight, subst, *, lift_sub]

private def combine (u v : Demand) (n : Nat) : Demand := fun i => u i + v i * n

private theorem lift_combine (u v : Demand) (n : Nat) :
    liftWeight (combine u v n) = combine (liftWeight u) (liftWeight v) n := by
  funext i
  cases i <;> simp [liftWeight, combine]

private theorem weight_combine (u v : Demand) (n : Nat) (e : Expr) :
    weight (combine u v n) e = weight u e + weight v e * n := by
  induction e generalizing u v <;>
    simp [weight, *, lift_combine, Nat.add_mul] <;> first | rfl | omega

private def unitAt (i : Nat) : Demand := fun j => if i = j then 1 else 0

def occurrences (i : Nat) (e : Expr) := weight (unitAt i) e

theorem occurrences_instantiate (i : Nat) (body x : Expr) :
    occurrences i (instantiate body x) =
      occurrences (i+1) body + occurrences 0 body * occurrences i x := by
  unfold occurrences instantiate
  rw [weight_subst, ← weight_combine]
  congr 1
  funext j
  cases j <;> simp [Function.comp, single, weight, unitAt, combine]

private theorem lift_unit (i : Nat) : liftWeight (unitAt i) = unitAt (i+1) := by
  funext j
  cases j <;> simp [liftWeight, unitAt]

theorem HasType.linear_count (h : HasType c p e a d)
    (entry : c[i]? = some (b,t)) (lin : b.usage = .linear) :
    occurrences i e = d i := by
  unfold occurrences
  induction h generalizing i with
  | sort | nat => rfl
  | var hv _ =>
    simp only [weight, unitAt, charge]
    split <;> grind
  | restrict _ _ _ ih _ => exact ih entry
  | pi _ _ _ _ ia it | sigma _ _ _ _ ia it | lam _ _ _ _ _ _ ia it _ =>
    simp only [weight, lift_unit, ia entry, it (i := i+1) (by exact entry), zero, Nat.zero_add]
  | app _ _ _ _ f x =>
    simp only [weight, f entry, x entry, add]
  | pair _ _ _ _ _ _ _ a x y =>
    rw [weight, a entry, x entry, y entry]
    simp [zero, add]
  | unpack _ _ _ _ x y =>
    simp only [weight, lift_unit, x entry, y (i := i+2) (by exact entry), add]

private theorem lambda_counts (h : HasType c p (lam b a body) ty d)
    (entry : c[i]? = some (s,t)) (lin : s.usage = .linear) :
    occurrences (i+1) body = d i ∧ (b.usage = .linear → occurrences 0 body = 1) ∧
    ∀ k b' a' r, ty = pi k b' a' r → b = b' := by
  generalize he : lam b a body = e at h
  induction h generalizing i <;> cases he
  case lam term _ =>
    refine ⟨term.linear_count (i := i+1) entry lin, ?_, by grind⟩
    intro lb
    rw [term.linear_count (i := 0) (b := b) (t := a) rfl lb]
    grind
  case restrict fit ih =>
    obtain ⟨hd,hl,hb⟩ := ih entry rfl
    refine ⟨hd,hl,?_⟩
    rintro k b' a' r rfl
    cases fit <;> apply hb <;> rfl

/-- A fully typed root redex preserves the number of occurrences of
    each outer linear variable, even if the reduct has no typing. -/
theorem HasType.beta_count (h : HasType c p (Expr.app (Expr.lam b a body) x) ty d)
    (entry : c[i]? = some (s,t)) (lin : s.usage = .linear) :
    occurrences i (instantiate body x) = d i := by
  generalize he : Expr.app (Expr.lam b a body) x = e at h
  induction h generalizing i <;> cases he
  case restrict ih => exact ih entry rfl
  case app _ fn _ arg safe _ =>
    obtain ⟨hd,hl,hb⟩ := lambda_counts fn entry lin
    have eq := hb _ _ _ _ rfl
    rw [occurrences_instantiate, hd, arg.linear_count entry lin]
    unfold add
    cases hu : b.usage with
    | linear => rw [hl hu, Nat.one_mul]
    | unrestricted =>
      rw [safe.1 (eq ▸ hu)]
      simp [zero]

/-- If the reduct can be typed in the same context, demand is fixed.
    No assumption of equality between the two result types is needed. -/
theorem HasType.beta_demand (h : HasType c p (Expr.app (Expr.lam b a body) x) ty d)
    (ht : HasType c q (instantiate body x) ty' d') : d = d' := by
  funext i
  have eq : (∃ s t, c[i]? = some (s,t) ∧ s.usage = .linear) → d i = d' i := by
    rintro ⟨_,_,entry,lin⟩
    exact (h.beta_count entry lin).symm.trans (ht.linear_count entry lin)
  by_cases hn : d i ≠ 0
  · exact eq (h.support i hn)
  by_cases hn' : d' i ≠ 0
  · exact eq (ht.support i hn')
  grind

/-- M0-H20: a term carrying demand cannot be moved into an index. -/
theorem HasType.no_index (h : HasType c p e a d) (used : d i ≠ 0) :
    ¬ HasType c .index e t u := by
  intro hx
  obtain ⟨_,_,entry,lin⟩ := h.support i used
  exact used ((h.linear_count entry lin).symm.trans
    ((hx.linear_count entry lin).trans (congrFun (hx.index_zero rfl) i)))

end Yuta.Typing

namespace Yuta.Call
open Expr

/-- Existing narrowing evidence survives simultaneous capture-avoiding
    substitution. This does not construct a typing of the new expression. -/
theorem Fits.substitute (h : Fits e a t) (σ : Sub) :
    Fits (subst σ e) (subst σ a) (subst σ t) := by
  induction h generalizing σ with
  | same => exact .same
  | limit => exact .limit
  | under calls _ ih => exact .under calls (ih (upSub σ))

end Yuta.Call
