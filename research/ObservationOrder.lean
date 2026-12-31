import research.LeastSystem

/-! 観測か操作を増やすと、`Same` は細かくなるか、同じままである。 -/
namespace Yuta.Foundation
variable {X A B O P : Type}

/-- `t` は `s` より多くを見せ、多くを許す。`s` の観測は `t` の観測から計算でき、
`s` の操作は `t` の操作のどれかと同じ1歩である。 -/
structure Shows (s : System X A O) (t : System X B P) (see : P → O) (act : A → B) : Prop where
  view : ∀ x, s.view x = see (t.view x)
  step : ∀ x a y, s.step x a y ↔ t.step x (act a) y

theorem Shows.finer {s : System X A O} {t : System X B P} {see act}
    (h : Shows s t see act) {x y : X} : Same t x y → Same s x y := by
  intro r
  refine ⟨_, Stable.of_forward s (classes t) ?_ ?_, r⟩
  · intro u v e
    exact (h.view u).trans ((congrArg see ((stable t).see e)).trans (h.view v).symm)
  · intro u v p a z e
    obtain ⟨w, f, q⟩ := (stable t).go p (act a) z ((h.step u a z).mp e)
    exact ⟨w, (h.step v a w).mpr f, q⟩

/-- 観測を増やして、本当に細かくなる例。答えは同じで、かかった歩数だけが違う。 -/
def answer : System Bool Empty Unit := ⟨fun _ => (), fun _ _ _ => False⟩
def timed : System Bool Empty (Unit × Nat) := ⟨fun x => ((), if x then 1 else 2), fun _ _ _ => False⟩

theorem timed.shows : Shows answer timed Prod.fst id :=
  ⟨fun _ => rfl, fun _ _ _ => Iff.rfl⟩

theorem timed.strict : Same answer true false ∧ ¬ Same timed true false := by
  constructor
  · refine ⟨fun _ _ => True, ⟨fun _ => rfl, ?_, ?_⟩, trivial⟩ <;>
      intro _ _ _ a <;> cases a
  · intro e
    have h : (1 : Nat) = 2 := congrArg Prod.snd ((stable timed).see e)
    exact Nat.noConfusion (Nat.succ.inj h)

/-- 操作を増やして、本当に細かくなる例。 -/
theorem act.strict : ∃ (X A B O : Type) (s : System X A O) (t : System X B O) (act : A → B) (x y : X),
    Shows s t id act ∧ Same s x y ∧ ¬ Same t x y := by
  let t : System Bool Unit Unit := ⟨answer.view, fun x _ y => x = true ∧ y = x⟩
  refine ⟨Bool, Empty, Unit, Unit, answer, t, Empty.elim, true, false,
    ⟨fun _ => rfl, ?_⟩, timed.strict.1, ?_⟩
  · intro _ a
    cases a
  · intro e
    obtain ⟨_, h, _⟩ := (stable t).go e () true ⟨rfl, rfl⟩
    exact Bool.noConfusion h.1

/-- Even if the current view is preserved, adding actions can invalidate
the quotient by that view. Reuse the strictness witness above. -/
theorem act.noViewQuotient : ∃ (X A O : Type) (t : System X A O),
    ¬ ∃ r, Exact t (Information.minimal t.view) r := by
  obtain ⟨X,_,B,O,s,t,_,x,y,h,eq,ne⟩ := act.strict
  refine ⟨X,B,O,t,?_⟩
  rintro ⟨_,p⟩
  have e : t.view x = t.view y :=
    (h.view x).symm.trans (((stable s).see eq).trans (h.view y))
  exact ne ((saved t).mp (lower t p ((Information.minimal_iff ..).mpr e)))

#print axioms act.noViewQuotient
#print axioms Shows.finer
#print axioms timed.shows
#print axioms timed.strict
#print axioms act.strict

end Yuta.Foundation
