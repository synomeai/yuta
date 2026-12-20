import research.K79

namespace Research.WorldBoundary

-- Relative to one observable contract on finite traces. A suffix may
-- contain the terminal result as an event, or be just a safety probe.
def SameFuture (accept : List E → Prop) (h k : List E) :=
  ∀ tail, accept (h ++ tail) ↔ accept (k ++ tail)

theorem extend {accept : List E → Prop} {h k : List E}
    (e : SameFuture accept h k) (more : List E) :
    SameFuture accept (h ++ more) (k ++ more) := by
  intro tail
  simpa only [List.append_assoc] using e (more ++ tail)

-- Sufficiency for answering queries about continuations. Updating the
-- summary incrementally needs a further law (or use the residual itself).
theorem sufficient (accept : List E → Prop) (summary : List E → S) :
    (∀ h k, summary h = summary k → SameFuture accept h k) ↔
    ∃ query : S → List E → Prop, ∀ h tail, query (summary h) tail ↔ accept (h ++ tail) := by
  constructor
  · intro eq
    refine ⟨fun s t => ∃ k, summary k = s ∧ accept (k ++ t),?_⟩
    intro h t
    exact ⟨fun ⟨k,e,v⟩ => (eq k h e t).mp v, fun v => ⟨h,rfl,v⟩⟩
  · rintro ⟨q,law⟩ h k e t
    rw [← law h t,← law k t,e]

-- Both prefixes satisfy the safety contract now. One more call distinguishes them.
abbrev atMostOne (h : List Unit) := h.length ≤ 1
theorem presentInsufficient : atMostOne [] ∧ atMostOne [()] ∧
    ¬ SameFuture atMostOne [] [()] := by
  refine ⟨by decide,by decide,fun eq => ?_⟩
  have bad := (eq [()]).mp (by decide)
  exact (by decide : ¬ atMostOne [(),()]) bad

def spent (h : List Unit) := min 2 h.length
theorem enough {h k : List Unit} (eq : spent h = spent k) : SameFuture atMostOne h k := by
  intro t
  unfold spent at eq
  simp only [atMostOne,List.length_append]
  omega
theorem update (h : List Unit) (e : Unit) :
    spent (h ++ [e]) = min 2 (spent h + 1) := by
  simp only [spent,List.length_append,List.length_singleton]
  omega

-- Two assignments have exactly the same world, total inventory, data
-- and generation. A request from the first holder distinguishes them.
open K78 K79 K76.Shares
def g : Heap := fun _ => 0
def x := ask (.put false (ticket g false)) (fun _ => ret false)
def owner := left g (demand x)
def other := right g (demand x)
theorem hiddenHolder :
    join (current g) owner other (total g) ∧
    join (current g) other owner (total g) ∧
    (launch g owner x).isSome ∧ (launch g other x).isNone :=
  ⟨splitSlots ..,(comm ..).mp (splitSlots ..),rfl,rfl⟩

-- No two local yes/no decisions combined solely by conjunction
-- characterize which pairs can start independently.
def y := ask (.put true (ticket g true)) (fun _ => ret true)
theorem notLocal :
    ¬ ∃ l r : Src → Prop, ∀ a b, (linkPair g a b).isSome = true ↔ l a ∧ r b := by
  rintro ⟨l,r,law⟩
  have lx := ((law x y).mp rfl).1
  have rx := ((law y x).mp rfl).2
  have bad : false = true := (law x x).mpr ⟨lx,rx⟩
  contradiction
end Research.WorldBoundary
