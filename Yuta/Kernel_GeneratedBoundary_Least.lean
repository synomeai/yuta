import Yuta.Kernel_GeneratedBoundary_Cut

namespace GeneratedBoundary
open CoGeneration.Simultaneous
variable {g : World} {Y : Type u}

def Good (l : Layout g) (F : g.Env → Y) (A : Mask) :=
  Cut l A ∧ Supports g F A

/-- A generated environment can be recovered from all its stored values,
including the length-indexed vectors in dependent slots. -/
theorem agreeAll (l : Layout g) (d e : g.Env)
    (h : Agree (fun _ => True) (g.read d) (g.read e)) : d = e := by
  have injective (a : Code) : Function.Injective (pack a) := by
    cases a with
    | num => exact fun _ _ eq => Value.num.inj eq
    | vec n => exact fun _ _ eq => Vector.toList_inj.mp (Value.vec.inj eq)
  induction l with
  | empty => rfl
  | @snoc g a l t ih =>
    obtain ⟨d,x⟩ := d
    obtain ⟨e,y⟩ := e
    have eq : d = e := ih d e (fun i _ => h (i+1) trivial)
    subst e
    exact congrArg (Sigma.mk d) (injective (a d) (Option.some.inj (h 0 trivial)))

theorem full (l : Layout g) (F : g.Env → Y) : Good l F (fun _ => True) := by
  refine ⟨admissible l ?_,fun d e h => congrArg F (agreeAll l d e h)⟩
  clear F
  induction l with
  | empty => trivial
  | snoc _ _ ih => exact ⟨ih,fun _ _ _ => trivial⟩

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
private theorem approx (l : Layout g) (F : g.Env → Y) (n : Nat) :
    ∃ A, Good l F A ∧ ∀ i, i < n → A i → least l F i := by
  classical
  induction n with
  | zero => exact ⟨_,full l F,fun _ e => by omega⟩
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

theorem supported (l : Layout g) (F : g.Env → Y) :
    Supports g F (least l F) := by
    intro d e same
    obtain ⟨A,ok,k⟩ := approx l F ((g.read d).length + (g.read e).length)
    apply ok.2
    intro i u
    by_cases h : i < (g.read d).length + (g.read e).length
    · exact same i (k i h u)
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

theorem exactCut {l : Layout g} (F : g.Env → Y)
    {A : Mask} (a : Cut l A) :
    Supports g F A ↔ ∀ i, least l F i → A i :=
  ⟨fun s _ h => h A ⟨a,s⟩,fun sub d e same =>
    supported l F d e (fun i h => same i (sub i h))⟩
end GeneratedBoundary
