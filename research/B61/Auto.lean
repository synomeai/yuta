import research.B61.Replay

namespace B61.Auto
open YutaLang YutaLang.Rows YutaLang.Laws YutaLang.Derivation

theorem forget {op b g} (h : Checked op b g) : Valid op g := by
  induction h with
  | leaf g fuel rest out run eq => exact .leaf g fuel rest out b run eq
  | split g fuel rest x k run mem ne enum _ ih =>
    exact .split g fuel rest x k run mem ne enum ih

-- Both product paths inspect exactly the same report. An accepted
-- explicit certificate can never become a pending automatic goal.
theorem omission {op : Equation.Op} {b : Bool} {g : Goal}
    (ok : discharge op b g = .ok ()) :
    ∃ r ev, derive op g = .ok r ∧ Derivation.infer r = .inl ev := by
  unfold discharge at ok
  cases he : derive op g with
  | error => simp [he,bind,Except.bind] at ok
  | ok r =>
    by_cases h : r.log.pending = []
    · exact ⟨r,⟨r.done h⟩,rfl,by simp [Derivation.infer,h]⟩
    · simp [he,requireMode,h,bind,Except.bind,throw] at ok

theorem complete {op g} (r : Part op g) (h : r.log.pending = []) : Valid op g :=
  r.done h

theorem legacy {op g} (r : Part op g) (h : r.log.pending = []) (b : Bool)
    (m : ∀ x ∈ r.log.modes, x = b) : Checked op b g :=
  r.uniform b h m

-- Transport the value observation, allowing a different mode and cost at
-- each leaf. More substantial re-partitioning requires fresh replay.
def Matches (p q : Equation.Op) : Prop :=
  (∀ input fuel out b rest, (p input).run fuel = (.ok (out,b),rest) →
    ∃ fuel' b' rest', (q input).run fuel' = (.ok (out,b'),rest')) ∧
  (∀ input fuel x k rest, (p input).run fuel = (.error (.need x k),rest) →
    ∃ fuel' rest', (q input).run fuel' = (.error (.need x k),rest'))

theorem changeBinding {p q g} (sim : Matches p q) (h : Valid p g) : Valid q g := by
  induction h with
  | leaf g fuel rest out b ev eq =>
    obtain ⟨f,b',r,hr⟩ := sim.1 _ _ _ _ _ ev
    exact .leaf g f r out b' hr eq
  | split g fuel rest x k ev mem ne enum _ ih =>
    obtain ⟨f,r,hr⟩ := sim.2 _ _ _ _ _ ev
    exact .split g f r x k hr mem ne enum ih

-- Exactly when forgetting details can retain a requested guarantee on
-- realizable runs. The factoring predicate need not be decidable.
def Stable (seen : X → Y) (req : X → Prop) :=
  ∀ a b, seen a = seen b → (req a ↔ req b)

theorem factors (seen : X → Y) (req : X → Prop) :
    Stable seen req ↔ ∃ law : Y → Prop, ∀ x, req x ↔ law (seen x) := by
  constructor
  · intro ok
    refine ⟨fun y => ∃ x, seen x = y ∧ req x, fun x => ⟨fun hx => ⟨x,rfl,hx⟩,?_⟩⟩
    rintro ⟨z,h,hz⟩
    exact (ok z x h).mp hz
  · rintro ⟨law,h⟩ a b same
    rw [h a,h b,same]

structure Run where
  value : Nat
  whole : Bool
  before : Nat
  after : Nat
  allocations : Nat

theorem identityHidden : ¬ Stable (fun r : Run => (r.value,r.whole))
    (fun r => r.before = r.after) := by
  intro h
  exact Nat.zero_ne_one ((h ⟨7,true,0,0,0⟩ ⟨7,true,0,1,1⟩ rfl).mp rfl)

theorem costHidden : ¬ Stable (fun r : Run => (r.value,r.whole,r.before,r.after))
    (fun r => r.allocations = 0) := by
  intro h
  exact Nat.one_ne_zero ((h ⟨7,true,0,0,0⟩ ⟨7,true,0,0,1⟩ rfl).mp rfl)

end B61.Auto
