/-! UK-H67. A consequence operator can have many fixed points. We want
exactly the statements valid in every closed interpretation. -/
namespace Yuta.Closure
variable {X : Type} (F : (X → Prop) → X → Prop)

def Closed (p : X → Prop) := ∀ {x}, F p x → p x
def Least (x : X) := ∀ p, Closed F p → p x
def Mono := ∀ {p q : X → Prop}, (∀ x, p x → q x) → ∀ x, F p x → F q x

theorem close (m : Mono F) : Closed F (Least F) := by
  intro x h p k
  exact k (m (fun _ a => a p k) _ h)

theorem fixed (m : Mono F) : F (Least F) = Least F := by
  funext x; apply propext
  refine ⟨fun h => close F m h,fun h => h (F (Least F)) ?_⟩
  exact fun {_} a => m (fun _ b => close F m b) _ a

/-- An arbitrary circular assumption alone produces no facts. -/
theorem loop (x : X) : ¬ Least (fun p => p) x := fun h => h (fun _ => False) (fun z => z)

theorem induction (m : Mono F) (P : X → Prop)
    (h : ∀ x, F (fun y => Least F y ∧ P y) x → P x) :
    ∀ x, Least F x → P x := by
  intro x j
  refine (j (fun y => Least F y ∧ P y) ?_).2
  intro y d
  exact ⟨close F m (m (fun _ z => z.1) y d),h y d⟩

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
  constructor
  · intro eq
    have c : Closed J (Least F) := eq ▸ close J m
    exact fun _ e => c (.inr e)
  · intro ok
    funext f
    refine propext ⟨fun h => h _ ?_,fun h => h _ ?_⟩
    · rintro i (l|r)
      · exact close F positive l
      · exact ok i r
    · exact fun {_} l => close J m (.inl l)

end Yuta.Closure
