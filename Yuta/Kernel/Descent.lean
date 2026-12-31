import Yuta.Kernel.Typing

/-! A child request carries the evidence appropriate to its context.
For a column it is just a proof, for a scope it includes a substitution. -/
namespace Yuta.Admission.WalkWith
open Yuta.Term
variable {I : Type} {M : I → Sort v}

/-- The children of a step are indexed by the evidence for their own
context. They are functions, never an allocated premise list. -/
abbrev Requests (A : {R : I} → M R → Expr → Type u) (t : Expr) :=
  ∀ {R} (m : M R) (x : Expr), sizeOf x < sizeOf t → A m x

/-- The immediate premises of a written expression. A checks a sibling,
B waits for a new context, and L collects fields. In an application the
function is requested lazily: substitution can instead ask for its domain
and body. The bounds exclude any recursive call on the parent. -/
@[inline] def premises {A B : Expr → Type} {L : List Expr → Type}
    (t : Expr) (go : ∀ x, sizeOf x < sizeOf t → A x)
    (under : ∀ x, sizeOf x < sizeOf t → B x)
    (many : ∀ xs, (∀ x ∈ xs, A x) → L xs)
    (univ : ∀ l, A (.univ l))
    (var : ∀ i, A (.var i))
    (global : ∀ k, A (.global k))
    (pi : ∀ k b a e, A a → B e → A (.pi k b a e))
    (sigma : ∀ b c a e, A a → B e → A (.sigma b c a e))
    (lam : ∀ k b a e, A a → B e → A (.lam k b a e))
    (app : ∀ f x, (∀ y, sizeOf y ≤ sizeOf f → A y) → A x →
      (∀ y, sizeOf y < sizeOf f → B y) → A (.app f x))
    (pack : ∀ a x y, A a → A x → A y → A (.pack a x y))
    (split : ∀ x m e, A x → B m → B e → A (.split x m e))
    (fam : ∀ k xs, L xs → A (.fam k xs))
    (intro : ∀ k i xs, L xs → A (.intro k i xs))
    (elim : ∀ k p m bs x, A m → L bs → A x → A (.elim k p m bs x)) : A t :=
  match t with
  | .univ l => univ l
  | .var i => var i
  | .global k => global k
  | .pi k b a e => pi k b a e (go a (by simp_wf; omega)) (under e (by simp_wf; omega))
  | .sigma b c a e => sigma b c a e (go a (by simp_wf; omega)) (under e (by simp_wf; omega))
  | .lam k b a e => lam k b a e (go a (by simp_wf; omega)) (under e (by simp_wf; omega))
  | .app f x => app f x (fun y _ => go y (by simp_wf; omega)) (go x (by simp_wf; omega))
      (fun y _ => under y (by simp_wf; omega))
  | .pack a x y => pack a x y (go a (by simp_wf; omega)) (go x (by simp_wf; omega)) (go y (by simp_wf; omega))
  | .split x m e => split x m e (go x (by simp_wf; omega)) (under m (by simp_wf; omega)) (under e (by simp_wf; omega))
  | .fam k xs => fam k xs (many xs fun x h => go x (by have := List.sizeOf_lt_of_mem h; simp_wf; omega))
  | .intro k i xs => intro k i xs (many xs fun x h => go x (by have := List.sizeOf_lt_of_mem h; simp_wf; omega))
  | .elim k p m bs x => elim k p m bs x (go m (by simp_wf; omega))
      (many bs fun x h => go x (by have := List.sizeOf_lt_of_mem h; simp_wf; omega)) (go x (by simp_wf; omega))

/-- A scope can substitute at a written lambda. Choose the premises
before asking for the function, so the body is never checked twice. -/
@[inline] def substituteAt {A B : Expr → Type} {f x : Expr}
    (left : ∀ y, sizeOf y ≤ sizeOf f → A y) (arg : A x)
    (inside : ∀ y, sizeOf y < sizeOf f → B y)
    (apply : ∀ f, IsLambda f = false → A f → A x → A (.app f x))
    (redex : ∀ k b a e, A a → A x → B e → A (.app (.lam k b a e) x)) : A (.app f x) := by
  cases f
  case lam k b a e =>
    exact redex k b a e (left a (by simp_wf; omega)) arg (inside e (by simp_wf; omega))
  all_goals exact apply _ rfl (left _ (Nat.le_refl _)) arg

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

/-- The conclusion can observe any property of the answer, including refusal.
A premise identifies a child's entire answer, so the parent may depend on it.
The smaller-term hypotheses describe admissible requests, not a visit log. -/
inductive descend.Derives : ∀ {R} (m : M R) (t : Expr), (A m t → Prop) → Prop where
  | step {R} (m : M R) (t : Expr) (child : Requests (M := M) (@A) t)
      (ih : ∀ {P} (p : M P) x h, descend.Derives p x (· = child p x h))
      {post : A m t → Prop} (out : post (node m t (@child))) :
      descend.Derives m t post

/-- Soundness and completeness for every observation of a step. -/
theorem descend.derives_iff (m : M S) (t : Expr) (post : A m t → Prop) :
    descend.Derives (A := @A) (@node) m t post ↔ post (descend (A := @A) (@node) m t) := by
  constructor
  · intro d
    induction d with
    | step n y child _ out ih =>
      rw [descend]
      have same : (fun {P} (p : M P) x (_ : sizeOf x < sizeOf y) =>
          descend (A := @A) (@node) p x) = @child := by
        funext P p x h; exact ih p x h
      rw [same]; exact out
  · revert post
    refine descend.induct (M := M) (fun _ n y => ∀ post,
      post (descend (A := @A) (@node) n y) → descend.Derives (A := @A) (@node) n y post) ?_ S m t
    intro R n y ih post out
    rw [descend] at out
    exact .step n y _ (fun p x h => ih p x h _ rfl) out

/-- Replacing a structural recursion by its step preserves every result
field, including suspended demands. -/
theorem descend.unique (f : ∀ {R} (p : M R) t, A p t)
    (eq : ∀ {R} (p : M R) t, f p t = node p t (fun q x _ => f q x))
    (m : M S) (t : Expr) : f m t = descend (A := @A) (@node) m t := by
  refine descend.induct (M := M) (fun _ p x => f p x = descend (A := @A) (@node) p x) ?_ S m t
  intro R p x ih
  rw [eq,descend]
  exact congrArg (@node _ p x) (by funext P q y h; exact ih q y h)


end

end Yuta.Admission.WalkWith
