import research.CompositionOrigin.Comprehension

/-! Logical pairing and spatial splitting at the level of admissibility.
A test can see a projection of the state and may be upward closed.
No syntactic substitution or structural typing rules are assumed. -/
namespace CompositionOrigin.Sharing
open Comprehension

variable {S O G D I : Type}

abbrev Join (S : Type) := S → S → S → Prop

theorem split (J : Join S) (P Q : S → Prop) (w : S) :
    combine J P Q w ↔ ∃ a b, J a b w ∧ P a ∧ Q b := by
  constructor
  · rintro ⟨⟨⟨a,b⟩,h⟩⟩; exact ⟨a,b,h⟩
  · rintro ⟨a,b,h⟩; exact ⟨⟨(a,b),h⟩⟩

def Up (L : O → O → Prop) (P : O → Prop) :=
  ∀ x y, L x y → P x → P y

/-- General criterion for substitution to commute with spatial pairing.
Exact observations use L = equality. With upward tests only the
downward closure of the attainable pairs can be recovered. -/
theorem transport (J : Join S) (K : Join O) (f : S → O)
    (L : O → O → Prop) (refl : ∀ x, L x x)
    (trans : ∀ x y z, L x y → L y z → L x z) :
    (∀ P Q, Up L P → Up L Q → ∀ w,
      combine J (P ∘ f) (Q ∘ f) w ↔ combine K P Q (f w)) ↔
    ∀ w x y, (∃ a b, J a b w ∧ L x (f a) ∧ L y (f b)) ↔
      ∃ u v, K u v (f w) ∧ L x u ∧ L y v := by
  constructor
  · intro h w x y
    simpa only [split,Function.comp_apply] using
      h (L x) (L y) (fun a b e d => trans x a b d e)
        (fun a b e d => trans y a b d e) w
  · intro h P Q p q w
    rw [split,split]
    constructor
    · rintro ⟨a,b,j,u,v⟩
      obtain ⟨c,d,k,l,r⟩ := (h w (f a) (f b)).mp ⟨a,b,j,refl _,refl _⟩
      exact ⟨c,d,k,p _ _ l u,q _ _ r v⟩
    · rintro ⟨a,b,j,u,v⟩
      obtain ⟨c,d,k,l,r⟩ := (h w a b).mpr ⟨a,b,j,refl _,refl _⟩
      exact ⟨c,d,k,p _ _ l u,q _ _ r v⟩

/-- Projections of a split support weakening of requirements.
A split preserving both observations supports contraction. -/
theorem sharing (J : Join S) (f : S → O)
    (L : O → O → Prop) (refl : ∀ x, L x x)
    (trans : ∀ x y z, L x y → L y z → L x z) (w : S) :
    (∀ P Q, Up L P → Up L Q →
      (combine J (P ∘ f) (Q ∘ f) w ↔ P (f w) ∧ Q (f w))) ↔
    (∀ a b, J a b w → L (f a) (f w) ∧ L (f b) (f w)) ∧
      ∃ a b, J a b w ∧ L (f w) (f a) ∧ L (f w) (f b) := by
  have up (x : O) : Up L (L x) := fun a b e d => trans x a b d e
  simp only [split,Function.comp_apply]
  constructor
  · intro h
    exact ⟨fun a b j => (h _ _ (up (f a)) (up (f b))).mp ⟨a,b,j,refl _,refl _⟩,
      (h _ _ (up (f w)) (up (f w))).mpr ⟨refl _,refl _⟩⟩
  · rintro ⟨proj,a,b,j,l,r⟩ P Q p q
    constructor
    · rintro ⟨c,d,k,u,v⟩
      exact ⟨p _ _ (proj c d k).1 u,q _ _ (proj c d k).2 v⟩
    · rintro ⟨u,v⟩
      exact ⟨a,b,j,p _ _ l u,q _ _ r v⟩

theorem diagonal (J : Join S) :
    (∀ P Q w, combine J P Q w ↔ P w ∧ Q w) ↔
    ∀ a b w, J a b w ↔ a = w ∧ b = w := by
  constructor
  · intro h a b w
    simpa [split,eq_comm] using h (· = a) (· = b) w
  · intro h P Q w
    simp [split,h,and_assoc]

/-- The context is shared, resources follow the law selected by it. -/
def indexed (J : G → Join S) : Join (G × S) :=
  fun a b w => a.1 = w.1 ∧ b.1 = w.1 ∧ J w.1 a.2 b.2 w.2

theorem fibre (J : G → Join S) (P Q : G × S → Prop) (g : G) (w : S) :
    combine (indexed J) P Q (g,w) ↔
      combine (J g) (fun a => P (g,a)) (fun b => Q (g,b)) w := by
  rw [split,split]
  constructor
  · rintro ⟨⟨_,a⟩,⟨_,b⟩,⟨rfl,rfl,h⟩,p,q⟩
    exact ⟨a,b,h,p,q⟩
  · rintro ⟨a,b,h,p,q⟩
    exact ⟨(g,a),(g,b),⟨rfl,rfl,h⟩,p,q⟩

def change (s : D → G) (w : D × S) := (s w.1,w.2)

/-- The resource law under substitution is forced, even for maps
that forget variables or identify two environments. -/
theorem reindex (J : G → Join S) (K : D → Join S) (s : D → G) :
    (∀ P Q w, combine (indexed K) (P ∘ change s) (Q ∘ change s) w ↔
      combine (indexed J) P Q (change s w)) ↔ K = J ∘ s := by
  constructor
  · intro h
    funext d a b w
    simpa [change,indexed,and_assoc,split] using
      h (fun z => z.2 = a) (fun z => z.2 = b) (d,w)
  · rintro rfl P Q ⟨d,w⟩
    rw [fibre]
    exact (fibre J P Q (s d) w).symm

theorem binder (A : G → Type) (s : D → G) (J : Sigma A → Join S) (P Q w) :
    combine (indexed (J ∘ lift A s)) (P ∘ change (lift A s)) (Q ∘ change (lift A s)) w ↔
      combine (indexed J) P Q (change (lift A s) w) :=
  (reindex J _ (lift A s)).mpr rfl P Q w

/-- Pure predicates need only the existence of some split. -/
theorem pureIff (J : G → Join S) (g : G) (w : S) :
    (∀ P Q : G → Prop, combine (indexed J) (P ∘ Prod.fst) (Q ∘ Prod.fst) (g,w)
      ↔ P g ∧ Q g) ↔ ∃ a b, J g a b w := by
  simp only [fibre]
  simp only [split,Function.comp_apply]
  constructor
  · intro h
    obtain ⟨a,b,j,_⟩ := (h (fun _ => True) (fun _ => True)).mpr ⟨trivial,trivial⟩
    exact ⟨a,b,j⟩
  · rintro ⟨a,b,j⟩ P Q
    exact ⟨fun ⟨_,_,_,e⟩ => e,fun e => ⟨a,b,j,e⟩⟩

/-- Each address has its own conserved stock. -/
abbrev Stock (I : Type) := I → Nat
def add : Join (Stock I) := fun a b w => ∀ i, a i + b i = w i
def need (a w : Stock I) := ∀ i, a i ≤ w i

theorem bill (a b w : Stock I) :
    combine add (need a) (need b) w ↔ ∀ i, a i + b i ≤ w i := by
  rw [split]
  constructor
  · rintro ⟨l,r,j,u,v⟩ i
    exact Nat.le_trans (Nat.add_le_add (u i) (v i)) (Nat.le_of_eq (j i))
  · intro h
    exact ⟨a,fun i => w i - a i,fun i => Nat.add_sub_of_le (by have := h i; omega),
      fun _ => Nat.le_refl _,fun i => by change b i ≤ w i - a i; have := h i; omega⟩

theorem independent (a b : Stock I) :
    (∀ w, need a w → need b w → combine add (need a) (need b) w) ↔
      ∀ i, a i = 0 ∨ b i = 0 := by
  simp only [bill]
  constructor
  · intro h i
    have e := h (fun j => max (a j) (b j))
      (fun _ => Nat.le_max_left ..) (fun _ => Nat.le_max_right ..) i
    omega
  · intro h w x y i
    have := h i
    have := x i
    have := y i
    omega

/-- Discard and contraction are separate issues. For upward demands
discard is sound, contraction uniformly holds only for zero cost. -/
theorem reusable (a : Stock I) :
    (∀ w, need a w → combine add (need a) (need a) w) ↔ ∀ i, a i = 0 := by
  simpa [show ∀ (p q : Prop), (p → p → q) ↔ (p → q) from by grind]
    using independent a a

theorem exactOne (a b : Stock I) :
    combine add (· = a) (· = b) (fun _ => 1) ↔
      ∀ i, (a i = 1 ∧ b i = 0) ∨ (a i = 0 ∧ b i = 1) := by
  simp [split,add]
  exact forall_congr' (fun i => by omega)

/-- An operation must preserve all compatible frames, including
their observations. Ownership here is relative to a specific update. -/
def Local (J : Join S) (u : S → S) (a : S) :=
  ∀ b w, J a b w → J (u a) b (u w)

variable {V : Type}
def heapJoin : Join (I → Option V) :=
  fun a b w => ∀ i, (a i = none ∧ b i = w i) ∨ (b i = none ∧ a i = w i)

def put [DecidableEq I] (i : I) (v : Option V) (a : I → Option V) :=
  fun j => if j = i then v else a j

/-- Overwrite or free at a fixed address. A missing address can
belong to the frame, so even freeing it silently would be unsound. -/
theorem owner [DecidableEq I] (i : I) (v : Option V) (a : I → Option V)
    (witness : V) :
    Local heapJoin (put i v) a ↔ a i ≠ none := by
  constructor
  · intro h e
    let b := put i (some witness) (fun _ => none)
    have j : heapJoin a b (put i (some witness) a) := by
      intro k
      by_cases t : k = i
      · subst k; exact Or.inl ⟨e,by simp [b,put]⟩
      · simp [put,b,t]
    have z := h _ _ j i
    simp [put,b] at z
    cases z.2.trans z.1
  · intro own b w h k
    by_cases t : k = i
    · subst k
      have e := h i
      simp [put,own] at e ⊢
      exact Or.inr e.1
    · simpa [put,t] using h k

theorem idle (J : Join S) (a : S) : Local J id a := fun _ _ j => j

/-- The same split permits shared reading of a present value, while
the update would also change the observation of the untouched side. -/
def agree : Join (I → Option V) :=
  fun a b w => ∀ i, (a i = none ∧ b i = w i) ∨ (b i = none ∧ a i = w i) ∨
    (a i = w i ∧ b i = w i)

theorem sharedConflict [DecidableEq I] (i : I) (a : I → Option V) (v : V)
    (h : a i = some v) :
    combine agree (fun b => b i = some v) (fun b => b i = some v) a ∧
    ¬ Local agree (put i none) a := by
  have j : agree a a a := fun _ => .inr (.inr ⟨rfl,rfl⟩)
  exact ⟨(split ..).mpr ⟨a,a,j,h,h⟩,fun localOp => by
    have bad := localOp _ _ j i
    simp [put,h] at bad⟩

/-- Full logical sharing and frame-preserving mutation are compatible
only at fixed points. No heap or arithmetic assumption is involved. -/
theorem frozen (J : Join S) (h : ∀ P Q w, combine J P Q w ↔ P w ∧ Q w)
    (u : S → S) (a : S) : Local J u a ↔ u a = a := by
  have d := (diagonal J).mp h
  constructor
  · intro l
    exact ((d _ _ _).mp (l a a ((d ..).mpr ⟨rfl,rfl⟩))).2.symm
  · intro e b w j
    obtain ⟨rfl,rfl⟩ := (d ..).mp j
    simpa only [e] using j

theorem time (J : Join S) (u v : S → S) (a : S)
    (h : Local J u a) (k : Local J v (u a)) : Local J (v ∘ u) a :=
  fun b w j => k b (u w) (h b w j)

/-- A single stock law. Lower bounds allow the unused token,
exact demands force a choice of one consuming side. -/
theorem spare :
    combine add (need (fun _ : Unit => 0)) (need (fun _ => 0)) (fun _ => 1) ∧
    ¬ combine add (· = fun _ : Unit => 0) (· = fun _ => 0) (fun _ => 1) := by
  rw [bill,exactOne]
  simp

/-- Idempotent join agrees with conjunction on upward tests although
it fails the full criterion. -/
theorem coarse :
    (∀ w : Nat, ∀ P Q, Up (· ≤ ·) P → Up (· ≤ ·) Q →
      (combine (fun a b c => max a b = c) P Q w ↔ P w ∧ Q w)) ∧
    ¬ (∀ P Q (w : Nat), combine (fun a b c => max a b = c) P Q w ↔ P w ∧ Q w) := by
  constructor
  · intro w
    apply (sharing (fun a b c => max a b = c) id (· ≤ ·)
      Nat.le_refl (fun _ _ _ => Nat.le_trans) w).mpr
    exact ⟨fun a b e => e ▸ ⟨Nat.le_max_left .., Nat.le_max_right ..⟩,
      w,w,Nat.max_self _,Nat.le_refl _,Nat.le_refl _⟩
  · intro h
    have e := ((diagonal _).mp h 0 1 1).mp rfl
    exact Nat.noConfusion e.1

/-- Any observation retained by a compatible frame forbids changing
that observation of the whole. No exclusivity assumption is needed. -/
theorem protectedRead (J : Join S) (u : S → S) (a b w : S)
    (j : J a b w) (h : Local J u a)
    (read : S → O) (stable : ∀ x z, J x b z → read z = read b) :
    read (u w) = read w :=
  (stable _ _ (h b w j)).trans (stable _ _ j).symm

/-- A present cell has exactly one side entitled to update it. -/
theorem oneWriter [DecidableEq I] {a b w : I → Option V}
    (j : heapJoin a b w) (i : I) (v : V) (live : w i = some v) (next : Option V) :
    (Local heapJoin (put i next) a ∧ ¬ Local heapJoin (put i next) b) ∨
    (Local heapJoin (put i next) b ∧ ¬ Local heapJoin (put i next) a) := by
  rw [owner i next a v,owner i next b v]
  rcases j i with ⟨x,y⟩ | ⟨x,y⟩ <;> simp [x,y,live]

/-- An operation on a paired context preserves all frames precisely
when it fixes the logical environment and acts locally on resources.
Existence of a split prevents vacuous locality. -/
theorem mixedLocal (J : G → Join S) (f : G → G) (u : G → S → S)
    (g : G) (a : S) (possible : ∃ b w, J g a b w) :
    Local (indexed J) (fun z => (f z.1,u z.1 z.2)) (g,a) ↔
      f g = g ∧ Local (J g) (u g) a := by
  constructor
  · intro h
    obtain ⟨b,w,j⟩ := possible
    have p : f g = g := (h (g,b) (g,w) ⟨rfl,rfl,j⟩).2.1.symm
    refine ⟨p,fun c z k => ?_⟩
    have e : J (f g) (u g a) c (u g z) := (h (g,c) (g,z) ⟨rfl,rfl,k⟩).2.2
    rwa [p] at e
  · rintro ⟨p,h⟩ ⟨d,b⟩ ⟨e,w⟩ ⟨rfl,rfl,j⟩
    simp only [indexed,p]
    exact ⟨trivial,trivial,h b w j⟩

end CompositionOrigin.Sharing
