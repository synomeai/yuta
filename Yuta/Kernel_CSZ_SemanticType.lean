import Yuta.Kernel_Information
import Yuta.Kernel_Minimality

open Yuta.Minimality (required)
open scoped Yuta.Minimality.Facts

namespace SemanticType
variable {X C : Type} (passes : X → C → Prop)

-- A test includes its context, permitted use and required observation.
def same (x y : X) := ∀ c, passes x c ↔ passes y c

theorem replace (x y : X) :
    passes x ≤ passes y ↔ ∀ goal : C → Prop, goal ≤ passes x → goal ≤ passes y := by
  constructor
  · exact fun h _ a c e => h c (a c e)
  · exact fun h => h (passes x) (fun _ e => e)

theorem equivalent (x y : X) :
    same passes x y ↔ passes x ≤ passes y ∧ passes y ≤ passes x :=
  ⟨fun h => ⟨fun c => (h c).mp,fun c => (h c).mpr⟩,
    fun h c => ⟨h.1 c,h.2 c⟩⟩

theorem unions (P : X → Prop) :
    (∀ x y, P x → passes x ≤ passes y → P y) ↔
    ∀ y, P y ↔ ∃ x, P x ∧ passes x ≤ passes y := by
  constructor
  · intro h y
    exact ⟨fun e => ⟨y,e,fun _ z => z⟩,fun ⟨x,e,t⟩ => h x y e t⟩
  · intro h x y e t
    exact (h y).mpr ⟨x,e,t⟩

-- An operation descends to observable classes precisely when representatives agree.
theorem operation (op : X → X) :
    Yuta.Information.Factors (passes ∘ op) passes ↔
    ∀ x y, same passes x y → same passes (op x) (op y) := by
  rw [Yuta.Information.profile_iff]
  simp only [Yuta.Information.Keeps, Function.comp_apply, funext_iff, eq_iff_iff, same]

-- Two positive requirements overlap. Their union needs disjunction.
theorem disjunctionNotExpressible :
    let bits := fun (x : Bool × Bool) (c : Bool) => (if c then x.1 else x.2) = true
    ¬ ∃ g : Bool → Prop, ∀ x, (x.1 = true ∨ x.2 = true) ↔ g ≤ bits x := by
  intro bits
  rw [Yuta.Minimality.expressible]
  intro h
  have bad := h (false,false) (by
    intro c a
    cases c
    · exact a (true,false) (.inl rfl)
    · exact a (false,true) (.inr rfl))
  simp at bad

-- Repeated ageing invalidates today's one-bit abstraction.
theorem birthdayGap :
    let adult := fun (x : Nat) (_ : Unit) => 18 ≤ x
    same adult 16 17 ∧ ¬ same adult 17 18 := by
  simp [same]

end SemanticType

namespace Recheck
variable {W I V O J : Type} (see : W → I → V) (judge : W → O)

theorem hitting (w : W) (keep : I → Prop) :
    (∀ z, (∀ i, keep i → see w i = see z i) → judge w = judge z) ↔ ∀ z, judge w ≠ judge z →
      ∃ i, keep i ∧ see w i ≠ see z i := by
  classical
  constructor
  · intro h z ne
    apply Classical.byContradiction
    intro none
    exact ne (h z (fun i k => Classical.byContradiction fun e => none ⟨i,k,e⟩))
  · intro h z eq
    apply Classical.byContradiction
    intro ne
    obtain ⟨i,k,b⟩ := h z ne
    exact b (eq i k)

-- Given only a partial view of the new world, require safety for all completions.
theorem minimal (possible : W → Prop) (test : W → J → O) (old : W) (redo : J → Prop)
    [DecidablePred redo] :
    (∀ w, possible w → (fun j => if redo j then test w j else test old j) = test w) ↔
    ∀ j, (∃ w, possible w ∧ test old j ≠ test w j) → redo j := by
  constructor
  · rintro h j ⟨w,p,ne⟩
    by_cases e : redo j
    · exact e
    · exact False.elim (ne (by simpa [e] using congrFun (h w p) j))
  · intro h w p
    funext j
    split
    · rfl
    · rename_i e
      exact Classical.byContradiction fun ne => e (h j ⟨w,p,ne⟩)
end Recheck

namespace SemanticType
variable {X C : Type} (passes : X → C → Prop)

-- Closing a set of examples under exactly their shared guarantees.
theorem least (P : X → Prop) :
    (∀ x, P x → required P passes ≤ passes x) ∧
    ∀ goal : C → Prop, (∀ x, P x → goal ≤ passes x) →
    ∀ x, required P passes ≤ passes x → goal ≤ passes x :=
  ⟨fun x h _ t => t x h,fun _ h _ u c e => u c (fun y p => h y p c e)⟩

theorem singleton (x y : X) :
    required (fun z => x = z) passes ≤ passes y ↔ passes x ≤ passes y :=
  ⟨fun h c k => h c (by rintro _ rfl; exact k), fun h c k => h c (k x rfl)⟩

-- Every combination of one value and one test must work.
theorem maximal (P : X → Prop) (G : C → Prop) :
    let safe := fun (U : X → Prop) (V : C → Prop) => ∀ x c, U x → V c → passes x c
    (safe P G ∧ ∀ U V, safe U V → P ≤ U → G ≤ V → U ≤ P ∧ V ≤ G) ↔
    (∀ x, P x ↔ G ≤ passes x) ∧ (∀ c, G c ↔ required P passes c) := by
  intro safe
  constructor
  · rintro ⟨h,m⟩
    have l : ∀ x, P x → G ≤ passes x := fun x p c g => h x c p g
    have r : ∀ c, G c → required P passes c := fun c g x p => h x c p g
    have a := m (fun x => G ≤ passes x) G (fun _ c t g => t c g) l (fun _ e => e)
    have b := m P (required P passes) (fun x _ p t => t x p) (fun _ e => e) r
    exact ⟨fun x => ⟨l x,a.1 x⟩,fun c => ⟨r c,b.2 c⟩⟩
  · rintro ⟨l,r⟩
    exact ⟨fun x c p g => (l x).mp p c g,fun _ _ h u v =>
      ⟨fun x e => (l x).mpr (fun c g => h x c e (v c g)),
       fun c e => (r c).mpr (fun x p => h x c (u x p) e)⟩⟩
end SemanticType

namespace Recheck
variable {I V O : Type} (f : (I → V) → O)

theorem global [DecidableEq I] (ids : List I) (all : ∀ i, i ∈ ids) (keep : I → Prop) :
    (∀ x y, (∀ i, keep i → x i = y i) → f x = f y) ↔
      ∀ i, (∃ x y, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y) → keep i := by
  classical
  constructor
  · rintro ok i ⟨x,y,s,ne⟩
    exact Classical.byContradiction fun h => ne (ok x y (fun j k =>
      s j (fun e => h (e ▸ k))))
  · intro h x y agree
    suffices ∀ l : List I, ∀ z, (∀ i, keep i → z i = y i) →
        (∀ j, j ∉ l → z j = y j) → f z = f y from
      this ids x agree (fun j no => False.elim (no (all j)))
    intro l
    induction l with
    | nil =>
      intro z _ outside
      exact congrArg f (funext fun j => outside j (by simp))
    | cons i l ih =>
      intro z a b
      let u := fun j => if j = i then y j else z j
      have one : f z = f u := by
        by_cases k : keep i
        · apply congrArg f
          funext j
          by_cases e : j = i
          · subst j; simp [u,a i k]
          · simp [u,e]
        · exact Classical.byContradiction (fun ne => k (h i ⟨z,u,fun j e => by simp [u,e],ne⟩))
      apply one.trans
      apply ih u
      · intro j k
        simp [u,a j k]
      · intro j no
        by_cases e : j = i
        · simp [u,e]
        · simp [u,e,b j (by simp [e,no])]
end Recheck

namespace SemanticType
-- One permitted update is a birthday. Each threshold remains observable.
theorem ageClass (threshold : Nat → Prop) (m : Nat)
    (last : threshold m) (bound : ∀ t, threshold t → t ≤ m) (x y : Nat) :
    let futureAge := fun (x : Nat) (q : Nat × Nat) => threshold q.1 ∧ q.1 ≤ x + q.2
    same futureAge x y ↔ min x m = min y m := by
  intro futureAge
  constructor
  · intro h
    have a := (h (m,m-x)).mp ⟨last,by simp; omega⟩
    have b := (h (m,m-y)).mpr ⟨last,by simp; omega⟩
    simp [futureAge] at a b
    omega
  · intro e
    rintro ⟨t,k⟩
    simp only [futureAge]
    exact and_congr_right fun ok => by have := bound t ok; omega

theorem birthday (m x : Nat) : min (x+1) m = min (min x m + 1) m := by omega
end SemanticType
