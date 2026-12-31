import Yuta.Kernel.Realization

/-! A child request carries the evidence appropriate to its context.
For a column it is just a proof, for a scope it includes a substitution. -/
namespace Yuta.Admission.WalkWith
open Yuta.Term Yuta.Decision.Total
variable {I : Type} {M : I → Sort v}

/-- The children of a step are indexed by the evidence for their own
context. They are functions, never an allocated premise list. -/
abbrev Requests (A : {R : I} → M R → Expr → Type u) (t : Expr) :=
  ∀ {R} (m : M R) (x : Expr), sizeOf x < sizeOf t → A m x

-- The only recursion over syntax. The result family can include a proof
-- and a table; even then the callback can only visit smaller expressions.
@[specialize] def descend {A : {R : I} → M R → Expr → Type u}
    (node : ∀ {R} (m : M R) (t : Expr),
      Requests (M := M) (@A) t → A m t)
    {S : I} (n : M S) (t : Expr) : A n t :=
  node n t (fun {R} m x _ => descend (@node) (S := R) m x)
termination_by sizeOf t

section
variable {S : I} {A : {R : I} → M R → Expr → Type u}
  (node : ∀ {R} (m : M R) (t : Expr), Requests (M := M) (@A) t → A m t)

/-- The inductive graph of an executable rule. The premises are a
well-founded induction hypothesis, not an assertion that every smaller
term was visited. Refusals are ordinary conclusions of this judgment. -/
inductive descend.Graph : ∀ {R} (m : M R) (t : Expr), A m t → Prop where
  | step {R} (m : M R) (t : Expr) (child : Requests (M := M) (@A) t)
      (ih : ∀ {P} (p : M P) x h, descend.Graph p x (child p x h)) :
      descend.Graph m t (node m t (@child))

theorem descend.graph_iff (m : M S) (t : Expr) (v : A m t) :
    descend.Graph (A := @A) (@node) m t v ↔ v = descend (A := @A) (@node) m t := by
  constructor
  · intro d
    induction d with
    | step n y child _ ih =>
      rw [descend]
      exact congrArg (@node _ n y) (by funext R p x h; exact ih p x h)
  · rintro rfl
    refine descend.induct (M := M) (fun _ n y => descend.Graph (A := @A) (@node) n y (descend (A := @A) (@node) n y)) ?_ S m t
    intro R n y ih
    rw [descend]
    exact .step n y _ (@ih)

/-- Replacing a structural recursion by its step preserves every result
field, including suspended demands. -/
theorem descend.unique (f : ∀ {R} (p : M R) t, A p t)
    (eq : ∀ {R} (p : M R) t, f p t = node p t (fun q x _ => f q x))
    (m : M S) (t : Expr) : f m t = descend (A := @A) (@node) m t := by
  apply (descend.graph_iff (A := @A) (@node) m t _).mp
  refine descend.induct (M := M) (fun _ p x =>
    descend.Graph (A := @A) (@node) p x (f p x)) ?_ S m t
  intro R p x ih
  rw [eq]
  exact .step p x _ (@ih)

end

section
variable {S : I} {A : {R : I} → M R → Expr → Type}
  (node : ∀ {R} (m : M R) (t : Expr), Requests (M := M) (@A) t → A m t)

/-- Each judgment includes exactly one result, possibly a refusal. -/
@[inline] def descend.real (n : M S) (t : Expr) : Yuta.Decision.Total.Real (descend.Graph (A := @A) (@node) n t) :=
  ⟨some (descend (A := @A) (@node) n t), fun v => by
    simp only [Option.map_some,id_eq,Option.some.injEq,descend.graph_iff,eq_comm]⟩

/-- Compose a recursive judgment with any represented observation.
The observer can use the proof of the judgment for free. -/
@[inline] def descend.realize (n : M S) (t : Expr) {α β : Type}
    {den : β → α} {q : A n t → Rule α}
    (read : ∀ v, descend.Graph (A := @A) (@node) n t v → Via den (q v)) :
    Via den (thenR (descend.Graph (A := @A) (@node) n t) q) :=
  Via.seqWith (q := q) (descend.real (A := @A) (@node) n t) read

end

end Yuta.Admission.WalkWith
