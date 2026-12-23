/- Abstract construction contracts. A completion may itself contain a typed
   substitution, a provider identity, and evidence. This model assumes that
   validity has been specified independently by the receiver. -/
namespace ToolchainContract

structure Goal (O : Type) where
  Answer : Type
  accepts : Answer → Prop
  observe : Answer → O

variable {O : Type} {G H K : Goal O}

def Possible (g : Goal O) (o : O) : Prop :=
  ∃ x, g.accepts x ∧ g.observe x = o

-- Forward planning G to H, backward reconstruction H to G.
structure Step (G H : Goal O) where
  rebuild : H.Answer → G.Answer
  sound : ∀ y, H.accepts y →
    G.accepts (rebuild y) ∧ G.observe (rebuild y) = H.observe y

def Step.thenStep (s : Step G H) (t : Step H K) : Step G K where
  rebuild z := s.rebuild (t.rebuild z)
  sound z hz := by
    obtain ⟨hy, ey⟩ := t.sound z hz
    obtain ⟨hx, ex⟩ := s.sound _ hy
    exact ⟨hx, ex.trans ey⟩

theorem Step.reflect (s : Step G H) {o : O} (h : Possible H o) :
    Possible G o := by
  obtain ⟨y, hy, ey⟩ := h
  obtain ⟨hx, ex⟩ := s.sound y hy
  exact ⟨_, hx, ex.trans ey⟩

def Keeps (G H : Goal O) := ∀ o, Possible G o → Possible H o

theorem composeKeeps (h : Keeps G H) (k : Keeps H K) : Keeps G K :=
  fun o ho => k o (h o ho)

theorem sameOptions (s : Step G H) (k : Keeps G H) (o : O) :
    Possible G o ↔ Possible H o := ⟨k o, s.reflect⟩

-- A locally valid choice may discard an observable alternative.
def both : Goal Bool := ⟨Bool, fun _ => True, id⟩
def fixed : Goal Bool := ⟨Bool, fun x => x = false, id⟩
def choose : Step both fixed := ⟨id, fun _ _ => ⟨trivial, rfl⟩⟩

theorem lostChoice : ¬ Keeps both fixed := by
  intro k
  obtain ⟨x, hx, he⟩ := k true ⟨true, trivial, rfl⟩
  change x = false at hx
  change x = true at he
  exact Bool.false_ne_true (hx.symm.trans he)

end ToolchainContract

namespace ToolchainContract
variable {O : Type}

/-- Apply an additional condition without changing the receiver's observation. -/
def narrow (G : Goal O) (c : G.Answer → Prop) : Goal O :=
  ⟨G.Answer, fun x => G.accepts x ∧ c x, G.observe⟩

def includeStep (G : Goal O) (c : G.Answer → Prop) : Step G (narrow G c) :=
  ⟨id, fun _ h => ⟨h.1, rfl⟩⟩

/-- B4.3e: a batch of pins c may be committed iff every supported
    observation has some (possibly different) completion satisfying c. -/
theorem safeIff (G : Goal O) (c : G.Answer → Prop) :
    Keeps G (narrow G c) ↔
    ∀ x, G.accepts x → ∃ y, G.accepts y ∧ c y ∧ G.observe y = G.observe x := by
  constructor
  · intro h x hx
    obtain ⟨y, hy, e⟩ := h _ ⟨x, hx, rfl⟩
    exact ⟨y, hy.1, hy.2, e⟩
  · rintro h _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hc,e⟩ := h x hx
    exact ⟨y, ⟨hy,hc⟩, e⟩

-- The second decision must be justified in the residual goal.
theorem sequential (G : Goal O) (c d : G.Answer → Prop)
    (first : Keeps G (narrow G c))
    (next : Keeps (narrow G c) (narrow (narrow G c) d)) :
    ∀ o, Possible G o ↔ Possible (narrow (narrow G c) d) o :=
  sameOptions ((includeStep G c).thenStep (includeStep (narrow G c) d))
    (composeKeeps first next)

def parity : Goal Bool := ⟨Bool × Bool, fun _ => True, fun p => xor p.1 p.2⟩
def leftZero : parity.Answer → Prop := fun x : Bool × Bool => x.1 = false
def rightZero : parity.Answer → Prop := fun x : Bool × Bool => x.2 = false

theorem staleDecisions :
    Keeps parity (narrow parity leftZero) ∧
    Keeps parity (narrow parity rightZero) ∧
    ¬ Keeps (narrow parity leftZero) (narrow (narrow parity leftZero) rightZero) := by
  refine ⟨?_, ?_, ?_⟩
  · intro o _
    exact ⟨(false,o), ⟨trivial,rfl⟩, by cases o <;> rfl⟩
  · intro o _
    exact ⟨(o,false), ⟨trivial,rfl⟩, by cases o <;> rfl⟩
  · intro h
    obtain ⟨x, hx, e⟩ := h true ⟨(false,true), ⟨trivial,rfl⟩, rfl⟩
    change xor x.1 x.2 = true at e
    rw [show x.1 = false from hx.1.2, show x.2 = false from hx.2] at e
    exact Bool.false_ne_true e

end ToolchainContract
