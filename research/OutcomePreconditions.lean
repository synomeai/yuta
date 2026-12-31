/-! The relational core of research/foundations/lean/YutaB6.lean
(8d0525b2), isolated from its former K11 action dependency.
Failure here means absence of a successful outcome. -/
namespace Yuta.B6.Policy
variable {S O P : Type}
abbrev Relation (S O : Type) := S → O → Prop
def enabledAt (r : Relation S O) (s : S) := ∃ o, r s o
def wp (r : Relation S O) (q : O → Prop) (s : S) :=
  enabledAt r s ∧ ∀ o, r s o → q o

theorem top (r : Relation S O) (s : S) :
    wp r (fun _ => True) s ↔ enabledAt r s :=
  ⟨And.left,fun h => ⟨h,fun _ _ => trivial⟩⟩
theorem recover (r : Relation S O) (s : S) (o : O) :
    r s o ↔ enabledAt r s ∧ ∀ q, wp r q s → q o := by
  exact ⟨fun h => ⟨⟨o,h⟩,fun _ k => k.2 o h⟩,
    fun ⟨e,h⟩ => h (r s) ⟨e,fun _ x => x⟩⟩
theorem separates (r d : Relation S O) (s : S) :
    (∀ q, wp r q s ↔ wp d q s) ↔ ∀ o, r s o ↔ d s o := by
  constructor
  · intro h o
    have e : enabledAt r s ↔ enabledAt d s := by rw [← top,← top,h]
    rw [recover r,recover d,e]
    simp only [h]
  · intro h q
    simp only [wp,enabledAt,h]
def chain (r : Relation S O) (d : Relation O P) : Relation S P :=
  fun s p => ∃ o, r s o ∧ d o p
theorem guardNeeded (r : Relation S O) (d : Relation O P) (s : S) (q : P → Prop) :
    wp r (wp d q) s ↔ wp (chain r d) q s ∧ ∀ o, r s o → enabledAt d o := by
  constructor
  · rintro ⟨⟨o,h⟩,k⟩
    obtain ⟨p,t⟩ := (k o h).1
    exact ⟨⟨⟨p,o,h,t⟩,fun a ⟨b,u,v⟩ => (k b u).2 a v⟩,fun _ e => (k _ e).1⟩
  · rintro ⟨⟨⟨_,o,h,_⟩,k⟩,l⟩
    exact ⟨⟨o,h⟩,fun b u => ⟨l b u,fun a v => k a ⟨b,u,v⟩⟩⟩
theorem hiddenBlock :
    let r : Relation Unit Bool := fun _ _ => True
    let d : Relation Bool Unit := fun b _ => b = true
    wp (chain r d) (fun _ => True) () ∧ ¬ wp r (wp d (fun _ => True)) () := by
  intro r d
  refine ⟨⟨⟨(),true,trivial,rfl⟩,fun _ _ => trivial⟩,?_⟩
  intro h
  obtain ⟨_,e⟩ := (h.2 false trivial).1
  cases e

end Yuta.B6.Policy

namespace Yuta.Foundation.OutcomeWP
open Yuta.B6.Policy
variable {X Y Z V : Type}

/-- Total correctness for a partial deterministic command. -/
def pre (f : X → Option Y) (Q : Y → Prop) (x : X) :=
  ∃ y, f x = some y ∧ Q y

theorem relational (f : X → Option Y) (Q : Y → Prop) (x : X) :
    pre f Q x ↔ wp (fun a b => f a = some b) Q x := by
  constructor
  · rintro ⟨y,e,q⟩
    exact ⟨⟨y,e⟩,fun z h => Option.some.inj (e.symm.trans h) ▸ q⟩
  · rintro ⟨⟨y,e⟩,all⟩; exact ⟨y,e,all _ e⟩

theorem weakest (f : X → Option Y) (Q : Y → Prop) (P : X → Prop) :
    (∀ x, P x → (f x).isSome = true ∧ ∀ y, f x = some y → Q y) ↔
    ∀ x, P x → pre f Q x := by
  simp only [relational,wp,enabledAt,Option.isSome_iff_exists]

/-- Specialization of Z5Type.State.wpSeq with the state threaded in Y. -/
theorem bind (f : X → Option Y) (k : Y → Option Z) (Q : Z → Prop) (x : X) :
    pre (fun x => (f x).bind k) Q x ↔ pre f (pre k Q) x := by
  cases h : f x <;> simp [pre,h]

/-- Predicate-valued factorization on all observations. No choice of a
representative is needed, even for unreachable observations. -/
theorem factor (see : X → V) (P : X → Prop) :
    (∃ R : V → Prop, ∀ x, R (see x) ↔ P x) ↔
    ∀ x y, see x = see y → (P x ↔ P y) := by
  constructor
  · rintro ⟨R,h⟩ x y e; rw [← h,← h,e]
  · intro h
    exact ⟨fun v => ∃ x, see x = v ∧ P x,fun y =>
      ⟨fun ⟨x,e,p⟩ => (h x y e).mp p,fun p => ⟨y,rfl,p⟩⟩⟩

theorem allPosts (see : X → V) (f : X → Option Y) :
    (∀ Q, ∃ R : V → Prop, ∀ x, R (see x) ↔ pre f Q x) ↔
    ∀ x y, see x = see y → f x = f y := by
  simp only [factor]
  constructor
  · intro h x y e
    have same := (separates (fun (_ : Unit) z => f x = some z)
      (fun _ z => f y = some z) ()).mp (fun Q =>
        (relational f Q x).symm.trans ((h Q x y e).trans (relational f Q y)))
    exact Option.ext same
  · intro h Q x y e; simp only [pre,h x y e]

#print axioms allPosts
#print axioms guardNeeded
#print axioms hiddenBlock
end Yuta.Foundation.OutcomeWP
