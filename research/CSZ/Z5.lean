import Std
import research.OutcomePreconditions

namespace Z5
variable {X Y Z W I B : Type}

abbrev Pred (A : Type) := A → Prop
abbrev Rel := Yuta.B6.Policy.Relation

-- The strongest pointwise envelope. Equality precisely when allowed
-- individual observations suffice, even for a restricted implementation space.
def hull (obs : Rel I B) (P : Pred I) (b : B) := ∃ i, P i ∧ obs i b
def only (obs : Rel I B) (Q : Pred B) (i : I) := ∀ b, obs i b → Q b

theorem adj (obs : Rel I B) (P : Pred I) (Q : Pred B) :
    (∀ b, hull obs P b → Q b) ↔ ∀ i, P i → only obs Q i := by
  constructor
  · exact fun h i hi b hb => h b ⟨i,hi,hb⟩
  · rintro h b ⟨i,hi,hb⟩; exact h i hi b hb

theorem localizable (obs : Rel I B) (P : Pred I) :
    (∃ Q, ∀ i, P i ↔ only obs Q i) ↔ ∀ i, only obs (hull obs P) i → P i := by
  constructor
  · rintro ⟨Q,e⟩ i h
    exact (e i).mpr fun b hb => (adj obs P Q).mpr (fun j => (e j).mp) b (h b hb)
  · exact fun h => ⟨_,fun i => ⟨fun hi b hb => ⟨i,hi,hb⟩,h i⟩⟩

-- Any family of constraints is a predicate. Restricting the language matters.
def allOf (q : I → Pred X) (x : X) := ∀ i, q i x
theorem singleton (p : Pred X) : allOf (fun _ : Unit => p) = p :=
  funext fun _ => propext ⟨fun h => h (),fun h _ => h⟩

def rows (declared : Pred X) (R : Rel X Y) (x : X) (y : Y) := declared x ∧ R x y

structure Contract (X Y : Type) where
  req : Pred X
  allow : Rel X Y

namespace Contract
open Yuta.B6.Policy (wp enabledAt chain guardNeeded)
def ok (s : Contract X Y) (r : Rel X Y) :=
  ∀ x, s.req x → wp r (s.allow x) x
def feasible (s : Contract X Y) := ∀ x, s.req x → enabledAt s.allow x

-- A feasible contract admits exactly its permitted rows as a witness.
theorem realizes (s : Contract X Y) (f : s.feasible) : s.ok (rows s.req s.allow) := by
  intro x hx
  obtain ⟨y,hy⟩ := f x hx
  exact ⟨⟨y,hx,hy⟩,fun _ h => h.2⟩

theorem possible (s : Contract X Y) : (∃ r, s.ok r) ↔ s.feasible := by
  constructor
  · rintro ⟨r,h⟩ x hx
    obtain ⟨⟨y,hy⟩,k⟩ := h x hx
    exact ⟨y,k y hy⟩
  · exact fun h => ⟨_,s.realizes h⟩

-- All partial relations are candidates. A missing output is observable.
def refines (s t : Contract X Y) := ∀ r, s.ok r → t.ok r
theorem refinement (s t : Contract X Y) (f : s.feasible) :
    s.refines t ↔ ∀ x, t.req x → s.req x ∧ ∀ y, s.allow x y → t.allow x y := by
  constructor
  · intro h x hx
    obtain ⟨⟨_,hi,_⟩,k⟩ := h _ (s.realizes f) x hx
    exact ⟨hi,fun j hj => k j ⟨hi,hj⟩⟩
  · intro h r hr x hx
    obtain ⟨hi,k⟩ := h x hx
    exact ⟨(hr x hi).1,fun j hj => k j ((hr x hi).2 j hj)⟩

def link (s : Contract X Y) (t : Contract Y Z) : Contract X Z :=
  ⟨fun x => s.req x ∧ ∀ y, s.allow x y → t.req y, chain s.allow t.allow⟩

theorem compose {s : Contract X Y} {t : Contract Y Z} {r : Rel X Y} {u : Rel Y Z}
    (a : s.ok r) (b : t.ok u) : (s.link t).ok (chain r u) := by
  rintro x ⟨hx,safe⟩
  refine ((guardNeeded r u x (chain s.allow t.allow x)).mp ?_).1
  obtain ⟨enabled,post⟩ := a x hx
  refine ⟨enabled,fun y hy => ?_⟩
  obtain ⟨runs,result⟩ := b y (safe y (post y hy))
  exact ⟨runs,fun z hz => ⟨y,post y hy,result z hz⟩⟩

theorem assoc (s : Contract X Y) (t : Contract Y Z) (u : Contract Z W) :
    (s.link t).link u = s.link (t.link u) := by
  unfold link
  congr 1
  · funext x; apply propext
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      exact ⟨a,fun y h => ⟨b y h,fun z k => c z ⟨y,h,k⟩⟩⟩
    · rintro ⟨a,b⟩
      refine ⟨⟨a,fun y h => (b y h).1⟩,?_⟩
      rintro z ⟨y,h,k⟩; exact (b y h).2 z k
  · funext x w; apply propext
    constructor
    · rintro ⟨z,⟨y,h,k⟩,l⟩; exact ⟨y,h,z,k,l⟩
    · rintro ⟨y,h,z,k,l⟩; exact ⟨z,⟨y,h,k⟩,l⟩

-- A reachable intermediate input cannot silently violate the next precondition.
theorem boundary (s : Contract X Y) (t : Contract Y Z) (f : s.feasible) (x : X) :
    (s.link t).req x ↔ s.req x ∧ ∀ r, s.ok r → ∀ y, r x y → t.req y := by
  constructor
  · exact fun h => ⟨h.1,fun _ hr y hy => h.2 y ((hr x h.1).2 y hy)⟩
  · exact fun h => ⟨h.1,fun y hy => h.2 _ (s.realizes f) y ⟨h.1,hy⟩⟩
end Contract

-- Separate existential witnesses for shape and behavior are insufficient.
theorem incoherent :
    let design := fun c : Bool => c = false
    let law := fun c : Bool => c = true
    (∃ c, design c) ∧ (∃ c, law c) ∧ ¬ ∃ c, design c ∧ law c := by decide

-- A sound but incomplete recognizer may reject a true obligation.
theorem reject :
    ∃ (P : Pred Bool) (k : Bool → Bool),
      (∀ x, k x = true → P x) ∧ ∃ x, P x ∧ k x = false :=
  ⟨fun _ => True,id,fun _ _ => trivial,false,trivial,rfl⟩
end Z5
