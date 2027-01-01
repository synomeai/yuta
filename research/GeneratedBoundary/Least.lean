import research.GeneratedBoundary.Cut

namespace GeneratedBoundary
open CoGeneration.Simultaneous
variable {g : World} {Y : Type u}

def Good (l : Layout g) (F : g.Env → Y) (A : Mask) :=
  Cut l A ∧ Supports g F A

/-- Semantic support, relative to a generated context and observation. -/
def least (l : Layout g) (F : g.Env → Y) : Mask :=
  fun i => ∀ A, Good l F A → A i

private theorem bothSupport {l : Layout g} {F : g.Env → Y} {A B : Mask}
    (p : Good l F A) (q : Good l F B) : Supports g F (meet A B) := by
  intro d e same
  obtain ⟨z,a,b⟩ := paste l A B p.1 q.1 d e same
  exact (p.2 d z a).trans (q.2 e z b).symm

theorem pairCut (l : Layout g) {A B : Mask}
    (p : Cut l A) (q : Cut l B) : Cut l (meet A B) := by
  induction l generalizing A B with
  | empty => trivial
  | snoc l t ih =>
    exact ⟨ih p.1 q.1,fun h => bothSupport (l := l) (A := tail A) (B := tail B)
      ⟨p.1,p.2 h.1⟩ ⟨q.1,q.2 h.2⟩⟩

theorem pairGood {l : Layout g} {F : g.Env → Y} {A B : Mask}
    (p : Good l F A) (q : Good l F B) : Good l F (meet A B) :=
  ⟨pairCut l p.1 q.1,bothSupport p q⟩

/-- Finite subintersection for a prefix. No finite enumeration of
environments, and no decision procedure for equality of observations. -/
private theorem approx {l : Layout g} {F : g.Env → Y} (start : ∃ A, Good l F A) (n : Nat) :
    ∃ A, Good l F A ∧ ∀ i, i < n → A i → least l F i := by
  classical
  induction n with
  | zero =>
    obtain ⟨A,h⟩ := start
    exact ⟨A,h,fun _ e => by omega⟩
  | succ n ih =>
    obtain ⟨A,h,a⟩ := ih
    by_cases t : least l F n
    · refine ⟨A,h,fun i e k => ?_⟩
      by_cases b : i = n
      · exact b.symm ▸ t
      · exact a i (by omega) k
    · unfold least at t
      obtain ⟨B,bu⟩ := Classical.not_forall.mp t
      obtain ⟨b,u⟩ := Classical.not_forall.mp bu
      refine ⟨meet A B,pairGood h b,fun i e k => ?_⟩
      by_cases z : i = n
      · exact (u (z ▸ k.2)).elim
      · exact a i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ e) z) k.1

theorem supported {l : Layout g} {F : g.Env → Y} (start : ∃ A, Good l F A) :
    Supports g F (least l F) := by
    intro d e same
    obtain ⟨A,ok,k⟩ := approx start ((g.read d).length + (g.read e).length)
    apply ok.2
    intro i u
    by_cases h : i < (g.read d).length + (g.read e).length
    · exact same i (k i h u)
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

/-- Closing infinitely many cuts uses finite approximation on each
pair of stores. The family is inhabited to provide the initial support. -/
theorem allCut (l : Layout g) {I : Type} (j : I) (A : I → Mask) (ok : ∀ i, Cut l (A i)) :
    Cut l (fun n => ∀ i, A i n) := by
  induction l generalizing A with
  | empty => trivial
  | @snoc g a l t ih =>
    refine ⟨ih (fun i => tail (A i)) (fun i => (ok i).1),?_⟩
    intro z d e h
    have good : ∀ i, Good l a (tail (A i)) := fun i => ⟨(ok i).1,(ok i).2 (z i)⟩
    exact supported ⟨_,good j⟩ d e (fun n u => h n (fun i => u _ (good i)))

theorem minimum {l : Layout g} {F : g.Env → Y} (start : ∃ A, Good l F A) :
    Good l F (least l F) := by
  refine ⟨?_,supported start⟩
  obtain ⟨A,p⟩ := start
  have h := allCut l (I := {A // Good l F A}) ⟨A,p⟩ (fun a => a.val) (fun a => a.property.1)
  simp only [Subtype.forall] at h
  exact h

theorem exactCut {l : Layout g} {F : g.Env → Y} (start : ∃ A, Good l F A)
    {A : Mask} (a : Cut l A) :
    Supports g F A ↔ ∀ i, least l F i → A i :=
  ⟨fun s _ h => h A ⟨a,s⟩,fun sub d e same =>
    (minimum start).2 d e (fun i h => same i (sub i h))⟩
end GeneratedBoundary
