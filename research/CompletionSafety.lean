import research.InternalCompletion

namespace CompletionSafety
open YutaCore YutaUsage YutaCheck InternalCompletion
variable {n m : Nat} {g : Ctx n} {h : Ctx m} {p : Plan n}
  {x A : Term n} {s t : Sub n m} {r u : Plan.Images n m}

-- h. Reuse the first plan assignment for the second substitution.
-- Supplied only asks for images with positive logical demand.
theorem samePlan (a : Accepted g x A p)
    (l : Admissible g h s r p) (k : Admissible g h t u p)
    (agree : ∀ i, modes g i ≠ .index → s i = t i) :
    p.replace r = p.replace u := by
  have z : Supplied h t r p.demand := by
    intro i pos
    have used : modes g i ≠ .index := by
      intro e
      have d := a.exact i (by rw [e]; rfl)
      rw [e] at d
      exact pos (by rw [d]; rfl)
    rw [← agree i used]
    exact l.images i pos
  exact (a.usage.substitute k.typed.images l.upper z).agree (Maps.identity _)
    (a.substitute k).usage

theorem sameCode (a : Accepted g x A p)
    (l : Admissible g h s r p) (k : Admissible g h t u p)
    (agree : ∀ i, modes g i ≠ .index → s i = t i) :
    YutaRun.emit (p.replace r) = YutaRun.emit (p.replace u) :=
  congrArg YutaRun.emit (samePlan a l k agree)

-- Attempt to extract the malformed index function of B4.2g by split.
-- The payload and the function are returned together, keeping x live.
def escape : Term 2 :=
  .split (badPack .index) (wk (fnSpec lin))
    (.pack (wk (wk (fnSpec lin))) (.var 1) (.var 0))
example : check 4 singleInput escape (fnSpec lin) = .error (.rejected .binder) := by rfl

-- i. Demand of the body, including erased evidence, for one call.
def below (d : Demand n) (g : Ctx n) :=
  ∀ i c, rank ((d i).get c) ≤ rank ((modes g i).weight.get c)
def body (v : Plan (n+1)) : Demand n := fun i => v.demand i.succ
def twiceDemand (d : Demand n) : Demand n := fun i => d i + d i

theorem twiceIff (v : Plan (n+1)) (bound : below (body v) g) :
    Capture g .many v ↔ below (twiceDemand (body v)) g := by
  have point (b : Mode) (d : D) (ok : ∀ c, rank (d.get c) ≤ rank (b.weight.get c)) :
      (b.weight.get 0 = .many ∨ d.get 0 = 0) ↔
        ∀ c, rank ((d+d).get c) ≤ rank (b.weight.get c) := by
    have a := ok 0
    have ord := d.ordered 0 1 (by decide)
    have z := ok 1
    have ch (c : Fin 2) : c = 0 ∨ c = 1 := by omega
    rw [show (∀ c, rank ((d+d).get c) ≤ rank (b.weight.get c)) ↔
          rank (d.get 0 + d.get 0) ≤ rank (b.weight.get 0) ∧
          rank (d.get 1 + d.get 1) ≤ rank (b.weight.get 1) from
        ⟨fun h => ⟨h 0,h 1⟩,fun h c => by rcases ch c with rfl|rfl; exact h.1; exact h.2⟩]
    generalize d.get 0 = l at *
    generalize d.get 1 = r at *
    cases b with
    | index => cases l <;> cases r <;> first | decide | contradiction
    | pass m => cases m <;> cases l <;> cases r <;> first | decide | contradiction
  exact ⟨fun h i => (point _ _ (bound i)).mp (h rfl i),
    fun h _ i => (point _ _ (bound i)).mpr (h i)⟩

-- A closed dependency set alone does not change a once-call signature.
example : check 4 singleInput (dropEvidence ghost) (.var 1) =
    .error (.rejected .sharing) := by rfl
example : check 4 (source era) box boxed = .error (.rejected .capture) := by rfl
example : (check 4 singleInput (.split wrapped (.var 2) (.var 1)) (.var 1)).isOk = true := by rfl
end CompletionSafety
