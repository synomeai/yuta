import Yuta.Kernel_Locality_Core
import Yuta.Ownership_Ownership

namespace Locality.Memory
open Research.Ownership CompositionOrigin.Incidence

abbrev State := Heap × Rights
def test (s : State) (d : Rights × Addr × Cell) :=
  Valid s.1 s.2 d.1 ∧ (∀ k, d.1 d.2.1 = some k → s.1 d.2.1 = d.2.2)

variable {h j : Heap} {a b f : Rights} {p : Addr} {g : Gen}

theorem characterize : le test (h,a) (j,b) ↔
    ∀ frame, Valid h a frame → Valid j b frame ∧
      ∀ i k, frame i = some k → j i = h i := by
  constructor
  · intro l frame ok
    have probe := fun i => l (frame,i,h i) ⟨ok,fun _ _ => rfl⟩
    exact ⟨(probe 0).1,fun i => (probe i).2⟩
  · rintro l ⟨frame,i,c⟩ ⟨ok,e⟩
    obtain ⟨v,t⟩ := l frame ok
    exact ⟨v,fun k z => (t i k z).trans (e k z)⟩

/-- No syntactic inspection of the command, even for a composite update. -/
theorem mustOwn (s : Valid h a f) (l : le test (h,a) (j,b))
    (live : active h p = some g) (changed : j p ≠ h p) :
    a p = some g ∧ f p = none := by
  rcases s p with ⟨_,r⟩ | ⟨z,u⟩
  · exact (changed ((characterize.mp l f s).2 p g (r.trans live))).elim
  · exact ⟨u.trans live,z⟩

theorem steps (t : Trace h a j b) : le test (h,a) (j,b) := by
  induction t with
  | done => exact fun _ e => e
  | more one _ ih =>
    have l := characterize.mpr (fun frame ok =>
      ⟨(preserves one ok).1,(preserves one ok).2.1⟩)
    exact fun d e => ih d (l d e)

/-- Necessity uses only the boundary. Sufficiency uses the availability
of the store command. Every requested payload can actually be installed. -/
theorem writeIff (s : Valid h a f) (live : active h p = some g) :
    (∀ v, le test (h,a) (write h p v,a)) ↔ a p = some g := by
  constructor
  · intro can
    have eq (v : Nat) (e : write h p v p = h p) : some v = (h p).value := by
      simpa [write,put] using congrArg Cell.value e
    by_cases e : write h p 0 p = h p
    · apply (mustOwn s (can 1) live _).1
      intro other
      have bad := (eq 0 e).trans (eq 1 other).symm
      contradiction
    · exact (mustOwn s (can 0) live e).1
  · exact fun own _ => steps (.more (.store own) .done)

private def full (n v : Nat) : Heap := fun _ => ⟨n,some v⟩
private def tickets (n : Nat) : Rights := fun _ => some n

/-- Compatibility with every frame cannot see corruption of the payload. -/
theorem silentCorruption :
    le (fun s : State => Valid s.1 s.2) (full 0 0,noneHeld) (full 0 1,noneHeld) ∧
    ¬ le test (full 0 0,noneHeld) (full 0 1,noneHeld) := by
  refine ⟨fun _ e => e,fun l => ?_⟩
  have e := (characterize.mp l (tickets 0) (fun _ => .inl ⟨rfl,rfl⟩)).2 0 0 rfl
  contradiction

/-- A fully private rollback passes every external test but is unreachable. -/
theorem rollback :
    le test (full 1 0,tickets 1) (full 0 0,tickets 0) ∧
    ¬ Trace (full 1 0) (tickets 1) (full 0 0) (tickets 0) := by
  constructor
  · apply characterize.mpr
    intro frame ok
    have z := fun i => (ok.exclusive (p := i) (g := 1) rfl).1
    exact ⟨fun i => .inr ⟨z i,rfl⟩,fun i _ e => by rw [z i] at e; contradiction⟩
  · intro t
    have bad : 1 ≤ 0 := (traceValid t (f := noneHeld) (fun _ => .inr ⟨rfl,rfl⟩)).2.2 0
    omega
end Locality.Memory
