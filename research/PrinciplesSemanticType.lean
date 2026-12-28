namespace SemanticType
variable {X C : Type} (passes : X → C → Prop)

-- A test includes its context, permitted use and required observation.
def refines (x y : X) := ∀ c, passes x c → passes y c
def same (x y : X) := ∀ c, passes x c ↔ passes y c
def admits (goal : C → Prop) (x : X) := ∀ c, goal c → passes x c

theorem replace (x y : X) :
    refines passes x y ↔ ∀ goal, admits passes goal x → admits passes goal y := by
  constructor
  · exact fun h _ a c e => h c (a c e)
  · exact fun h => h (passes x) (fun _ e => e)

theorem equivalent (x y : X) :
    same passes x y ↔ refines passes x y ∧ refines passes y x :=
  ⟨fun h => ⟨fun c => (h c).mp,fun c => (h c).mpr⟩,
    fun h c => ⟨h.1 c,h.2 c⟩⟩

-- Which classes can be expressed by a single conjunction of available tests?
def common (P : X → Prop) (c : C) := ∀ x, P x → passes x c
theorem expressible (P : X → Prop) :
    (∃ goal, ∀ x, P x ↔ admits passes goal x) ↔
    ∀ x, admits passes (common passes P) x → P x := by
  constructor
  · rintro ⟨g,h⟩ x a
    exact (h x).mpr (fun c e => a c (fun y hy => (h y).mp hy c e))
  · exact fun h => ⟨common passes P,fun x => ⟨fun e c t => t x e,h x⟩⟩

theorem unions (P : X → Prop) :
    (∀ x y, P x → refines passes x y → P y) ↔
    ∀ y, P y ↔ ∃ x, P x ∧ admits passes (passes x) y := by
  constructor
  · intro h y
    exact ⟨fun e => ⟨y,e,fun _ z => z⟩,fun ⟨x,e,t⟩ => h x y e t⟩
  · intro h x y e t
    exact (h y).mpr ⟨x,e,t⟩

-- An operation descends to observable classes precisely when representatives agree.
def profile (x : X) := passes x
theorem operation (op : X → X) :
    (∃ f : (C → Prop) → (C → Prop), ∀ x, f (profile passes x) = profile passes (op x)) ↔
    ∀ x y, same passes x y → same passes (op x) (op y) := by
  have eq (x y : X) : same passes x y ↔ profile passes x = profile passes y :=
    ⟨fun h => funext fun c => propext (h c),fun h c => Iff.of_eq (congrFun h c)⟩
  constructor
  · rintro ⟨f,h⟩ x y e
    apply (eq _ _).mpr
    rw [← h,← h,(eq _ _).mp e]
  · intro h
    refine ⟨fun p c => ∃ x, profile passes x = p ∧ passes (op x) c,?_⟩
    intro x
    funext c
    apply propext
    exact ⟨fun ⟨y,e,t⟩ => (h y x ((eq _ _).mpr e) c).mp t,fun t => ⟨x,rfl,t⟩⟩

-- Two positive requirements overlap. Their union needs disjunction.
abbrev bits (x : Bool × Bool) (c : Bool) := (if c then x.1 else x.2) = true
def eitherBit (x : Bool × Bool) := x.1 = true ∨ x.2 = true
example : ¬ ∃ g, ∀ x, eitherBit x ↔ admits bits g x := by
  rw [expressible]
  intro h
  have bad := h (false,false) (by
    intro c a
    cases c
    · exact a (true,false) (.inl rfl)
    · exact a (false,true) (.inr rfl))
  simp [eitherBit] at bad

-- Repeated ageing invalidates today's one-bit abstraction.
abbrev adult (x : Nat) (_ : Unit) := 18 ≤ x
example : same adult 16 17 ∧ ¬ same adult 17 18 := by
  simp [same,adult]

end SemanticType

namespace Recheck
variable {W I V O J : Type} (see : W → I → V) (judge : W → O)
def fixes (w : W) (keep : I → Prop) :=
  ∀ z, (∀ i, keep i → see w i = see z i) → judge w = judge z

theorem hitting (w : W) (keep : I → Prop) :
    fixes see judge w keep ↔ ∀ z, judge w ≠ judge z →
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
def dirty (possible : W → Prop) (test : W → J → O) (old : W) (j : J) :=
  ∃ w, possible w ∧ test old j ≠ test w j

theorem minimal (possible : W → Prop) (test : W → J → O) (old : W) (redo : J → Prop)
    [DecidablePred redo] :
    (∀ w, possible w → (fun j => if redo j then test w j else test old j) = test w) ↔
    ∀ j, dirty possible test old j → redo j := by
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
def close (P : X → Prop) := admits passes (common passes P)
theorem least (P : X → Prop) :
    (∀ x, P x → close passes P x) ∧
    ∀ goal, (∀ x, P x → admits passes goal x) →
    ∀ x, close passes P x → admits passes goal x :=
  ⟨fun x h _ t => t x h,fun _ h _ u c e => u c (fun y p => h y p c e)⟩

theorem singleton (x y : X) :
    close passes (fun z => x = z) y ↔ refines passes x y := by
  simp [close,admits,common,refines]

-- Every combination of one value and one test must work.
def safe (P : X → Prop) (G : C → Prop) :=
  ∀ x c, P x → G c → passes x c

theorem maximal (P : X → Prop) (G : C → Prop) :
    (safe passes P G ∧
      ∀ U V, safe passes U V → (∀ x, P x → U x) → (∀ c, G c → V c) →
        (∀ x, U x → P x) ∧ (∀ c, V c → G c)) ↔
    (∀ x, P x ↔ admits passes G x) ∧ (∀ c, G c ↔ common passes P c) := by
  constructor
  · rintro ⟨h,m⟩
    have l : ∀ x, P x → admits passes G x := fun x p c g => h x c p g
    have r : ∀ c, G c → common passes P c := fun c g x p => h x c p g
    have a := m (admits passes G) G (fun _ c t g => t c g) l (fun _ e => e)
    have b := m P (common passes P) (fun x _ p t => t x p) (fun _ e => e) r
    exact ⟨fun x => ⟨l x,a.1 x⟩,fun c => ⟨r c,b.2 c⟩⟩
  · rintro ⟨l,r⟩
    exact ⟨fun x c p g => (l x).mp p c g,fun _ _ h u v =>
      ⟨fun x e => (l x).mpr (fun c g => h x c e (v c g)),
       fun c e => (r c).mpr (fun x p => h x c (u x p) e)⟩⟩
end SemanticType

namespace Recheck
variable {I V O : Type} (f : (I → V) → O)

def essential (i : I) :=
  ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

theorem global [DecidableEq I] (ids : List I) (all : ∀ i, i ∈ ids) (keep : I → Prop) :
    (∀ x y, (∀ i, keep i → x i = y i) → f x = f y) ↔
      ∀ i, essential f i → keep i := by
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
def futureAge (threshold : Nat → Prop) (x : Nat) (q : Nat × Nat) :=
  threshold q.1 ∧ q.1 ≤ x + q.2

theorem ageClass (threshold : Nat → Prop) (m : Nat)
    (last : threshold m) (bound : ∀ t, threshold t → t ≤ m) (x y : Nat) :
    same (futureAge threshold) x y ↔ min x m = min y m := by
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
