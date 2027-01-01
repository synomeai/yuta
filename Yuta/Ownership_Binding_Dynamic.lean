import Yuta.Ownership_Binding_Fundamental

/-! A second, more general reading of the cut. No predicted value,
no fixed bill, and no assumption that a read commutes with adding
stock. The type witness is the actual value, not the source expression. -/
namespace Binding.Dynamic
variable {H G D E : Type} {A : Ty G} {B : Ty (Ext G A)}
abbrev Run (H G : Type) (A : Ty G) := ∀ g, H → Option (A g × H)
abbrev Join (H : Type) := H → H → H → Prop

def Local (J : Join H) (t : Run H G A) :=
  ∀ g h v k f w, t g h = some (v,k) → J h f w → ∃ l, t g w = some (v,l) ∧ J k f l

def Valid (P : G → H → Prop) (t : Run H G A) (Q : ∀ g, A g → H → Prop) :=
  ∀ g h, P g h → Code.observes (t g h) (Q g)

def cut (s : D → G) (u : Run H D (A ∘ s)) (b : Run H (Ext G A) B) :
    Run H D (SumT A B ∘ s) := fun d h =>
  (u d h).bind fun (x,j) =>
    (b ⟨s d,x⟩ j).map fun (y,k) => (⟨x,y⟩,k)

/-- Strongest intermediate condition with the witness and state tied
to the same run. -/
def middle (s : D → G) (u : Run H D (A ∘ s)) (P : D → H → Prop)
    (d : D) (x : A (s d)) (j : H) := ∃ h, P d h ∧ u d h = some (x,j)

/-- An exact compositional characterization, with explicit substitution
and a dependent intermediate assertion. The suffix may mention the
original environment d, not just its image s d. -/
def Split (s : D → G) (u : Run H D (A ∘ s)) (b : Run H (Ext G A) B)
    (P : D → H → Prop) (Q : ∀ d, SumT A B (s d) → H → Prop) :=
  ∃ M : ∀ d, A (s d) → H → Prop, Valid P u M ∧
    ∀ d x j, M d x j → Code.observes (b ⟨s d,x⟩ j) (fun y => Q d ⟨x,y⟩)

theorem outcome (s : D → G) (u : Run H D (A ∘ s)) (b : Run H (Ext G A) B)
    (d : D) (h k : H) (x : A (s d)) (y : B ⟨s d,x⟩) :
    cut s u b d h = some (⟨x,y⟩,k) ↔
      ∃ j, u d h = some (x,j) ∧ b ⟨s d,x⟩ j = some (y,k) := by
  unfold cut
  constructor
  · intro e
    obtain ⟨⟨v,j⟩,a,r⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨⟨z,l⟩,c,q⟩ := Option.map_eq_some_iff.mp r
    cases q
    exact ⟨_,a,c⟩
  · rintro ⟨j,a,c⟩
    simp [a,c]

theorem split_iff (s : D → G) (u : Run H D (A ∘ s)) (b : Run H (Ext G A) B)
    (P : D → H → Prop) (Q : ∀ d, SumT A B (s d) → H → Prop) :
    Valid P (cut s u b) Q ↔ Split s u b P Q := by
  constructor
  · intro v
    refine ⟨middle (A := A) s u P,?_,?_⟩
    · intro d h p
      obtain ⟨⟨x,y⟩,k,e,_⟩ := v d h p
      obtain ⟨j,a,_⟩ := (outcome ..).mp e
      exact ⟨_,_,a,h,p,a⟩
    · rintro d x j ⟨h,p,a⟩
      obtain ⟨⟨w,y⟩,k,e,q⟩ := v d h p
      obtain ⟨m,c,r⟩ := (outcome ..).mp e
      rw [a] at c
      cases c
      exact ⟨_,_,r,q⟩
  · rintro ⟨M,m,n⟩ d h p
    obtain ⟨x,j,a,i⟩ := m d h p
    obtain ⟨y,k,c,q⟩ := n d x j i
    exact ⟨⟨x,y⟩,k,(outcome ..).mpr ⟨j,a,c⟩,q⟩

theorem localCut (s : D → G) (u : Run H D (A ∘ s)) (b : Run H (Ext G A) B)
    {J : Join H} (lu : Local J u) (lb : Local J b) : Local J (cut s u b) := by
  rintro d h ⟨x,y⟩ k f w e z
  obtain ⟨j,a,c⟩ := (outcome ..).mp e
  obtain ⟨j',a',z'⟩ := lu _ _ _ _ _ _ a z
  obtain ⟨k',c',z''⟩ := lb _ _ _ _ _ _ c z'
  exact ⟨_,(outcome ..).mpr ⟨_,a',c'⟩,z''⟩

/-- Base correctness and all compatible extensions with the same
witness. For necessity we include the base even for nonunital J. -/
def Framed (J : Join H) (P : G → H → Prop) (t : Run H G A)
    (Q : ∀ g, A g → H → Prop) :=
  ∀ g h, P g h → ∃ v k, t g h = some (v,k) ∧ Q g v k ∧
    ∀ f w, J h f w → ∃ z, t g w = some (v,z) ∧ J k f z

theorem fundamental (s : D → G) (u : Run H D (A ∘ s)) (b : Run H (Ext G A) B)
    {J : Join H} (lu : Local J u) (lb : Local J b)
    (P : D → H → Prop) (Q : ∀ d, SumT A B (s d) → H → Prop) :
    Framed J P (cut s u b) Q ↔ Split s u b P Q := by
  rw [← split_iff]
  constructor
  · intro t d h p
    obtain ⟨v,k,e,q,_⟩ := t d h p
    exact ⟨v,k,e,q⟩
  · intro t d h p
    obtain ⟨v,k,e,q⟩ := t d h p
    exact ⟨v,k,e,q,fun _ _ => localCut s u b lu lb _ _ _ _ _ _ e⟩

def additive : Join Heap := fun h f w => w = add h f

theorem codeLocal (t : Code G A) : Local additive t.eval := by
  intro g h v k f w e z
  change w = add h f at z
  subst w
  exact ⟨_,t.locality e f,rfl⟩

theorem agree (s : D → G) (u : Code D (A ∘ s)) (b : Code (Ext G A) B) :
    (Code.cut s u b).eval = cut s u.eval b.eval := by
  funext d h
  simp only [Code.cut,Code.eval,Code.run_sub,cut]
  rfl

theorem codeFundamental (s : D → G) (u : Code D (A ∘ s)) (b : Code (Ext G A) B)
    (P : D → Heap → Prop) (Q : ∀ d, SumT A B (s d) → Heap → Prop) :
    Framed additive P (Code.cut s u b).eval Q ↔ Split s u.eval b.eval P Q := by
  rw [agree]
  exact fundamental _ _ _ (codeLocal u) (codeLocal b) _ _
end Binding.Dynamic
