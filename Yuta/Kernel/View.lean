import Yuta.Kernel.Binding

/-! M0.35a. Observation for binder policies only. Neither relation
    establishes formation, conversion, or permission to execute a term. -/
namespace Yuta.TypeView
open Expr

inductive Head : Expr → Expr → Prop where
  | stop (h : ∀ f x, a ≠ app f x) : Head a a
  | stuck (hf : Head f g) (h : ∀ b a t, g ≠ lam b a t) :
      Head (app f x) (app g x)
  | beta (hf : Head f (lam b a t)) (ht : Head (instantiate t x) r) :
      Head (app f x) r

inductive Observes : Expr → Expr → Prop where
  | stop (h : Head a v) (other : ∀ k b d t, v ≠ pi k b d t) : Observes a v
  | fn (h : Head a (pi k b d t)) (tail : Observes t r) :
      Observes a (pi k b d r)

theorem Head.unique (ha : Head a v) (hb : Head a w) : v = w := by
  induction ha generalizing w <;> cases hb <;> grind

theorem Observes.unique (ha : Observes a v) (hb : Observes a w) : v = w := by
  induction ha generalizing w <;> cases hb <;> grind [Head.unique]

theorem Head.beta_iff :
    Head (app (lam b d t) x) v ↔ Head (instantiate t x) v := by
  constructor
  · intro h
    cases h with
    | stop h => exact (h _ _ rfl).elim
    | stuck hf h => cases hf; exact (h _ _ _ rfl).elim
    | beta hf ht => cases hf; exact ht
  · exact fun h => .beta (.stop (by grind)) h

/-- A head beta step preserves every observable result, even under
    an open context. This does not establish formation of either side. -/
theorem Observes.beta_iff :
    Observes (app (lam b d t) x) v ↔ Observes (instantiate t x) v := by
  constructor
  · intro h
    cases h with
    | stop h n => exact .stop (Head.beta_iff.mp h) n
    | fn h r => exact .fn (Head.beta_iff.mp h) r
  · intro h
    cases h with
    | stop h n => exact .stop (Head.beta_iff.mpr h) n
    | fn h r => exact .fn (Head.beta_iff.mpr h) r

def whnf : Nat → Expr → Option Expr
  | 0, _ => none
  | n+1, .app f x => do
    let h ← whnf n f
    match h with
    | .lam _ _ body => whnf n (instantiate body x)
    | _ => some (.app h x)
  | _+1, t => some t

def view : Nat → Expr → Option Expr
  | 0, _ => none
  | n+1, t => do
    let h ← whnf (n+1) t
    match h with
    | .pi k b a r => return .pi k b a (← view n r)
    | _ => some h

theorem whnf_sound (h : whnf n a = some v) : Head a v := by
  induction n generalizing a v with
  | zero => contradiction
  | succ n ih =>
    cases a <;> simp only [whnf, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    case app =>
      obtain ⟨g,hg,h⟩ := h
      split at h
      · exact .beta (ih hg) (ih h)
      · cases h
        exact .stuck (ih hg) (by grind)
    all_goals subst v; exact .stop (by grind)

theorem view_sound (h : view n a = some v) : Observes a v := by
  induction n generalizing a v with
  | zero => contradiction
  | succ n ih =>
    rw [view] at h
    simp only [Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨g,hg,h⟩ := h
    split at h
    · simp only [Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at h
      obtain ⟨r,hr,rfl⟩ := h
      exact .fn (whnf_sound hg) (ih hr)
    · cases h
      exact .stop (whnf_sound hg) (by grind)

end Yuta.TypeView
