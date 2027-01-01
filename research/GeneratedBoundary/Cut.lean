import research.GeneratedBoundary.Reads

namespace GeneratedBoundary
open CoGeneration.Simultaneous
variable {g : World}

def tail (A : Mask) : Mask := fun i => A (i+1)
def Structural : {g : World} → Layout g → Mask → Prop
  | _, .empty, _ => True
  | _, .snoc l t, A =>
    Structural l (tail A) ∧ (A 0 → ∀ i, deps t i → tail A i)

abbrev Bits := Nat → Bool
def onBits (b : Bits) : Mask := fun i => b i
def expand {a : Fam g} (t : Ty g a) (b : Bits) : Bits :=
  fun i => b (i+1) || (b 0 && deps t i)

/-- Single pass from the newest slot to the oldest. -/
def close : {g : World} → Layout g → Bits → Bits
  | _, .empty, b => b
  | _, .snoc l t, b => fun
    | 0 => b 0
    | i+1 => close l (expand t b) i

theorem hull (l : Layout g) (b : Bits) :
    Structural l (onBits (close l b)) ∧
    (∀ i, b i → close l b i = true) ∧
    ∀ A, Structural l A → (∀ i, b i → A i) → ∀ i, close l b i → A i := by
  induction l generalizing b with
  | empty => exact ⟨trivial, fun _ h => h,fun _ _ h => h⟩
  | snoc l t ih =>
    obtain ⟨c,u,v⟩ := ih (expand t b)
    refine ⟨⟨c,?_⟩,?_,?_⟩
    · intro z i e
      change b 0 = true at z
      exact u i (by simp [expand,z,e])
    · rintro (_|i) e
      · exact e
      · exact u i (by simp [expand,e])
    · intro A ok sub i e
      cases i with
      | zero => exact sub 0 e
      | succ i =>
        apply v (tail A) ok.1 _ i e
        intro j k
        simp only [expand,Bool.or_eq_true,Bool.and_eq_true] at k
        exact k.elim (sub _) fun h => ok.2 (sub 0 h.1) j h.2

def Supports (g : World) {Y : Type u} (F : g.Env → Y) (A : Mask) :=
  ∀ d e, Agree A (g.read d) (g.read e) → F d = F e

/-- Extensional admissibility. A selected slot must have its type
determined by the selected older slots. -/
def Cut : {g : World} → Layout g → Mask → Prop
  | _, .empty, _ => True
  | _, .snoc (g := g) (a := a) l _, A =>
    Cut l (tail A) ∧ (A 0 → Supports g a (tail A))

theorem admissible (l : Layout g) {A : Mask} (u : Structural l A) : Cut l A := by
  induction l generalizing A with
  | empty => trivial
  | snoc l t ih =>
    exact ⟨ih u.1,fun h _ _ e => typeStable t (fun i k => e i (u.2 h i k))⟩

def meet (A B : Mask) : Mask := fun i => A i ∧ B i

private theorem repack {a b : Code} (v : El a) (e : a = b) :
    ∃ w : El b, pack a v = pack b w := by
  subst b
  exact ⟨v,rfl⟩

/-- Paste two partial views of dependent environments. Outside both
cuts neither input value need typecheck, so a fresh inhabitant is used. -/
theorem paste (l : Layout g) (A B : Mask) (ca : Cut l A) (cb : Cut l B)
    (d e : g.Env) (same : Agree (meet A B) (g.read d) (g.read e)) :
    ∃ z : g.Env, Agree A (g.read d) (g.read z) ∧ Agree B (g.read e) (g.read z) := by
  induction l generalizing A B with
  | empty => exact ⟨(),fun _ _ => rfl,fun _ _ => rfl⟩
  | @snoc g a l t ih =>
    obtain ⟨z,u,v⟩ := ih (tail A) (tail B) ca.1 cb.1 d.1 e.1
      (fun i h => same (i+1) h)
    have head : ∃ w : El (a z),
        (A 0 → pack (a d.1) d.2 = pack (a z) w) ∧
        (B 0 → pack (a e.1) e.2 = pack (a z) w) := by
      by_cases p : A 0
      · obtain ⟨w,eq⟩ := repack d.2 (ca.2 p _ _ u)
        exact ⟨w,fun _ => eq,fun q => (Option.some.inj (same 0 ⟨p,q⟩)).symm.trans eq⟩
      by_cases q : B 0
      · obtain ⟨w,eq⟩ := repack e.2 (cb.2 q _ _ v)
        exact ⟨w,fun h => (p h).elim,fun _ => eq⟩
      have any (c : Code) : Nonempty (El c) := by
        cases c with
        | num => exact ⟨(0 : Nat)⟩
        | vec n => exact ⟨Vector.replicate n false⟩
      obtain ⟨w⟩ := any (a z)
      exact ⟨w,fun h => (p h).elim,fun h => (q h).elim⟩
    obtain ⟨w,p,q⟩ := head
    refine ⟨⟨z,w⟩,?_,?_⟩
    · rintro (_|i) h
      · exact congrArg some (p h)
      · exact u i h
    · rintro (_|i) h
      · exact congrArg some (q h)
      · exact v i h
end GeneratedBoundary
