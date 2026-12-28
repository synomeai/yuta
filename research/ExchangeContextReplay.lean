import research.PrinciplesClosureAgreement

/-! Caching proved positive facts; not caching failed searches. -/
namespace Yuta.ContextExchange.Replay
open Closure
variable {X : Type} (F : (X → Prop) → X → Prop) (cache : X → Prop)

def seeded (P : X → Prop) (x : X) := F P x ∨ cache x

theorem exactCache (m : Mono F) :
    Least (seeded F cache) = Least F ↔ ∀ x, cache x → Least F x :=
  redundant F m (fun _ => cache) (fun _ _ h => h)

/-- A common set of local rules certifies both uses, without assuming
that every consequence of the old spec carries over. -/
theorem retained (old new shared : (X → Prop) → X → Prop)
    (mo : Mono old) (mn : Mono new)
    (l : ∀ P x, shared P x → old P x) (r : ∀ P x, shared P x → new P x)
    (trace : ∀ x, cache x → Least shared x) :
    Least (seeded old cache) = Least old ∧ Least (seeded new cache) = Least new := by
  rw [exactCache _ _ mo,exactCache _ _ mn]
  exact ⟨fun x h => trace x h _ (fun s => close _ mo (l _ _ s)),
         fun x h => trace x h _ (fun s => close _ mn (r _ _ s))⟩

theorem kernel {saved : Fact → Prop} (ok : ∀ x, saved x → Holds x)
    {d s x a u} :
    Least (seeded Closure.Layer saved) (.ok d s x a u) ↔ OneContext.TermOK d s x a u := by
  rw [(exactCache _ _ positive).mpr ok]
  exact acceptance

theorem circular :
    (∀ x : Unit, True → (fun p => p) (fun _ => True) x) ∧
    Least (seeded (fun p => p) (fun _ : Unit => True)) ≠ Least (fun p => p) := by
  constructor
  · exact fun _ _ => trivial
  · intro eq
    exact loop () ((exactCache _ _ (fun h => h)).mp eq () trivial)

end Yuta.ContextExchange.Replay
