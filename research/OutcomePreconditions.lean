import research.Information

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
/-- Recover the set of outcomes from all postconditions. The two
computations need not start in the same state or use the same state type. -/
theorem separates {T : Type} (r : Relation S O) (d : Relation T O) (s : S) (t : T) :
    (∀ q, wp r q s ↔ wp d q t) ↔ ∀ o, r s o ↔ d t o := by
  constructor
  · intro h o
    have e := (top r s).symm.trans ((h _).trans (top d t))
    refine (recover r s o).trans (Iff.trans ?_ (recover d t o).symm)
    exact and_congr e ⟨fun a q w => a q ((h q).mpr w), fun a q w => a q ((h q).mp w)⟩
  · intro h q
    exact ⟨fun ⟨⟨o,e⟩,all⟩ => ⟨⟨o,(h o).mp e⟩,fun y a => all y ((h y).mpr a)⟩,
      fun ⟨⟨o,e⟩,all⟩ => ⟨⟨o,(h o).mpr e⟩,fun y a => all y ((h y).mp a)⟩⟩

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

/-- Sequential composition, including state threaded through the result in Z5Type.State.wpSeq. -/
theorem bind (f : X → Option Y) (k : Y → Option Z) (Q : Z → Prop) (x : X) :
    pre (fun x => (f x).bind k) Q x ↔ pre f (pre k Q) x := by
  constructor
  · rintro ⟨z,e,q⟩
    change (f x).bind k = some z at e
    cases h : f x with
    | none => rw [h] at e; contradiction
    | some y => rw [h] at e; exact ⟨y,h,z,e,q⟩
  · rintro ⟨y,h,z,e,q⟩
    exact ⟨z, (congrArg (·.bind k) h).trans e, q⟩

/-- Testing membership in each equivalence class distinguishes exactly the
optional results modulo that equivalence. Failure passes no class test. -/
theorem rel_iff (R : Y → Y → Prop) (eqv : Equivalence R) (r s : Option Y) :
    Option.Rel R r s ↔ ∀ z, pre id (R · z) r ↔ pre id (R · z) s := by
  constructor
  · intro h z
    cases h with
    | none => exact Iff.rfl
    | some e =>
      have pass (y : Y) : pre id (R · z) (some y) ↔ R y z :=
        ⟨fun ⟨_,a,b⟩ => (Option.some.inj a).symm ▸ b, fun b => ⟨_,rfl,b⟩⟩
      exact (pass _).trans ((Iff.intro (eqv.trans (eqv.symm e)) (eqv.trans e)).trans (pass _).symm)
  · intro h
    cases r with
    | none =>
      cases s with
      | none => exact .none
      | some y =>
        obtain ⟨_,bad,_⟩ := (h y).mpr ⟨y,rfl,eqv.refl y⟩
        cases bad
    | some x =>
      obtain ⟨y,e,k⟩ := (h x).mp ⟨x,rfl,eqv.refl x⟩
      change s = some y at e
      exact e.symm ▸ Option.Rel.some (eqv.symm k)

/-- Equality tests alone suffice when every postcondition is available. -/
theorem sameResult (f : X → Option Y) (x y : X) :
    f x = f y ↔ ∀ Q, pre f Q x ↔ pre f Q y := by
  constructor
  · intro e Q
    exact iff_of_eq (congrArg (pre id Q) e)
  · intro h
    have rel := (rel_iff Eq ⟨Eq.refl,Eq.symm,Eq.trans⟩ (f x) (f y)).mpr (fun z => h (· = z))
    generalize f x = u, f y = v at rel ⊢
    cases rel with
    | none => rfl
    | some e => exact congrArg some e

theorem allPosts (see : X → V) (f : X → Option Y) :
    (∀ Q, ∃ R : V → Prop, ∀ x, R (see x) ↔ pre f Q x) ↔
    ∀ x y, see x = see y → f x = f y := by
  rw [Yuta.Information.answers_iff see (pre f)]
  simp only [Yuta.Information.Keeps, funext_iff, eq_iff_iff, sameResult f]

#print axioms allPosts
#print axioms guardNeeded
#print axioms hiddenBlock
end Yuta.Foundation.OutcomeWP
