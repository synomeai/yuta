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
