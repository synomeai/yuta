import Yuta.Kernel.Expr

/-! Directional call contracts. No conversion of domains, rewriting of
    opaque result types or traversal of type constructors. -/
namespace Yuta.Call
open Expr

inductive Fits : Expr → Expr → Expr → Prop where
  | same : Fits e a a
  | limit : Fits e (.pi .unrestricted b a t) (.pi .linear b a t)
  | under (calls : j = Usage.unrestricted → k = Usage.unrestricted)
      (body : Fits e t s) :
      Fits (.lam b a e) (.pi k b a t) (.pi j b a s)

theorem Fits.trans (h : Fits e a b) (g : Fits e b c) : Fits e a c := by
  induction h generalizing c with
  | same => exact g
  | limit =>
    cases g with
    | same => exact .limit
    | under _ t => exact .under (by simp) t
  | under k _ ih =>
    cases g with
    | same => exact .under k (ih .same)
    | limit => exact .under (by simp) (ih .same)
    | under j t => exact .under (fun h => k (j h)) (ih t)

theorem Fits.pi (h : Fits e (.pi k b a t) (.pi j d x s)) :
    b = d ∧ a = x ∧ (j = .unrestricted → k = .unrestricted) := by
  cases h <;> simp_all

theorem Fits.opaque (h : Fits e (.pi k b a t) (.pi j d x s))
    (hidden : ∀ p u body, e ≠ lam p u body) : t = s := by
  cases h <;> grind

/-- Traverse a visible lambda spine once. A variable or application
    exposes only the outer call contract. -/
def accepts : Expr → Expr → Expr → Bool
  | .lam p u e, .pi k b a t, .pi j d x s =>
    b == d && a == x && (k == .unrestricted || j == .linear) &&
      (if p == b && u == a then accepts e t s else t == s)
  | _, .pi k b a t, .pi j d x s =>
    b == d && a == x && (k == .unrestricted || j == .linear) && t == s
  | _, a, x => a == x

private theorem outer (hc : k = Usage.unrestricted ∨ j = Usage.linear) :
    Fits e (.pi k b a t) (.pi j b a t) := by
  cases k <;> cases j <;> first | exact .same | exact .limit | simp_all

theorem accepts_sound (h : accepts e a x = true) : Fits e a x := by
  induction e, a, x using accepts.induct <;> rw [accepts] at h
  all_goals try assumption
  all_goals simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  · rename_i ih
    obtain ⟨⟨⟨rfl,rfl⟩,hc⟩,hr⟩ := h
    split at hr
    · rename_i h
      obtain ⟨rfl,rfl⟩ := h
      exact .under (by grind) (ih hr)
    · have eq := beq_iff_eq.mp hr
      rw [eq]
      exact outer hc
  · obtain ⟨⟨⟨rfl,rfl⟩,hc⟩,rfl⟩ := h
    exact outer hc
  · rw [h]
    exact .same

private theorem accepts_outer (h : k = Usage.unrestricted ∨ j = Usage.linear) :
    accepts e (.pi k b a t) (.pi j b a t) = true := by
  induction t generalizing k j e b a with
  | pi m p u r _ ih =>
    have tail := fun x => ih (e := x) (b := p) (a := u) (k := m) (j := m)
      (by cases m <;> simp)
    cases e <;> simp [accepts, h, tail]
  | _ => cases e <;> simp [accepts, h]

theorem accepts_complete (h : Fits e a x) : accepts e a x = true := by
  induction h with
  | same =>
    rename_i e a
    cases a with
    | pi k => exact accepts_outer (by cases k <;> simp)
    | _ => simp [accepts]
  | limit => exact accepts_outer (by simp)
  | under hc _ ih =>
    rw [accepts]
    simp [ih]
    rename_i j k _ _ _ _ _ _
    cases j <;> simp_all

end Yuta.Call
