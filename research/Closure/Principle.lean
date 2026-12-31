import Yuta.Kernel.LeastClosure

namespace Yuta.Closure
variable {X : Type} (F : (X → Prop) → X → Prop)

/-- An arbitrary circular assumption alone produces no facts. -/
theorem loop (x : X) : ¬ Least (fun p => p) x := fun h => h (fun _ => False) (fun z => z)

/-- Adding any collection of shortcuts is safe exactly when each shortcut
is derivable from the existing clauses on the existing least interpretation. -/
theorem redundant (positive : Mono F) (extra : (X → Prop) → X → Prop) (p : Mono extra) :
    Least (fun P f => F P f ∨ extra P f) = (Least F) ↔
    ∀ f, extra (Least F) f → (Least F) f := by
  let J := fun P f => F P f ∨ extra P f
  have m : Mono J := by
    rintro a b h f (l|r)
    · exact .inl (positive h _ l)
    · exact .inr (p h _ r)
  have sub : ∀ P, Closed J P → Closed F P := fun _ c {_} h => c (.inl h)
  constructor
  · intro eq
    have c : Closed J (Least F) := eq ▸ close J m
    exact fun _ e => c (.inr e)
  · intro ok
    have h := ((minimal F positive).strengthen sub).mpr
      (fun {_} e => Or.elim e (fun a => close F positive a) (ok _))
    exact (minimal J m).facts_eq h

end Yuta.Closure
