import research.ResourceOrigin.ResourceSemantics

/-! Recover binder contracts and argument charging without using a table
of grants. Spatial generation and history substitution are different
operations: a set of generators need not be closed under composition. -/
namespace Yuta.GrantBasis
open Yuta.ContractBasis Yuta.ResourceBalance Yuta.ResourceAlgebra Yuta.Origin

/-- A repertoire of legal slots spans every legal stock by nonempty
finite spatial composition. The unit may be supplied explicitly. -/
def Spans (xs : List Stock) :=
  (∀ s ∈ xs, Legal s) ∧
  ∀ P : Stock → Prop, (∀ s ∈ xs, P s) →
    (∀ a b, P a → P b → P (par a b)) → ∀ s, Legal s → P s

theorem spans_iff (xs : List Stock) :
    Spans xs ↔ (∀ s ∈ xs, Legal s) ∧ basis ⊆ xs := by
  constructor
  · rintro ⟨valid,gen⟩
    refine ⟨valid,?_⟩
    have closed' : ∀ a b, (Legal a ∧ (Basic a → a ∈ xs)) →
        (Legal b ∧ (Basic b → b ∈ xs)) →
        Legal (par a b) ∧ (Basic (par a b) → par a b ∈ xs) := by
      rintro a b ⟨ha,ia⟩ ⟨hb,ib⟩
      refine ⟨closed ha hb,fun atom => ?_⟩
      rcases atom.2 a b ha hb rfl with rfl|rfl
      · simp [par,ContractBasis.empty,Flow.parallel] at atom ⊢; exact ib atom
      · simp [par,ContractBasis.empty,Flow.parallel] at atom ⊢; exact ia atom
    intro s h
    have atom := (enumerated s).mp h
    exact (gen (fun t => Legal t ∧ (Basic t → t ∈ xs))
      (fun t ht => ⟨valid t ht,fun _ => ht⟩) closed' s atom.1).2 atom
  · rintro ⟨valid,sub⟩
    exact ⟨valid,fun P base add => generate P (base _ (sub (by decide : ContractBasis.empty ∈ basis)))
      (fun a ha => base a (sub ((enumerated a).mpr ha))) add⟩

theorem minimum : Spans basis ∧ ∀ xs, Spans xs → 7 ≤ xs.length := by
  refine ⟨(spans_iff _).mpr ⟨fun s h => ((enumerated s).mp h).1,fun _ h => h⟩,?_⟩
  intro xs h
  rw [← census.2.1]
  exact census.1.length_le_of_subset ((spans_iff xs).mp h).2

/-- If the unit is available for free only the six nonempty slots
are indispensable. -/
theorem free_unit (xs : List Stock) :
    Spans (ContractBasis.empty :: xs) ↔
    (∀ s ∈ xs, Legal s) ∧ basis.erase ContractBasis.empty ⊆ xs := by
  rw [spans_iff,List.forall_mem_cons,and_iff_right (by decide : Legal ContractBasis.empty)]
  simp only [List.subset_def,List.mem_cons,census.1.mem_erase_iff]
  grind

theorem six :
    Spans (ContractBasis.empty :: basis.erase ContractBasis.empty) ∧
    (basis.erase ContractBasis.empty).length = 6 ∧
    ∀ xs, Spans (ContractBasis.empty :: xs) → 6 ≤ xs.length := by
  refine ⟨(free_unit _).mpr ⟨fun s h => ((enumerated s).mp (List.mem_of_mem_erase h)).1,
    List.Subset.refl _⟩,by decide,?_⟩
  intro xs h
  exact Nat.le_of_succ_le_succ (minimum.2 _ h)

/-- Read a representative history directly from a stock. Count an initial
token once and a returned one once more. Live events also count logically. -/
def history (s : Stock) : Paths :=
  let live := s.r.need + s.r.give
  List.replicate live true ++ List.replicate (s.l.need + s.l.give - live) false

def bill (s : Stock) (arg rest : Paths) := plug (history s) arg ++ rest

variable {Z : Type} (A : Tokens Z)

/-- A maximum is required to pass the tests itself and to be obtainable
from every passing history by extension, up to observable equivalence. -/
def Maximum (s : Stock) (w : Paths) :=
  ResourceSemantics.test A s w ∧
  ∀ v, ResourceSemantics.test A s v → ∃ suffix, ResourceSemantics.Same A (v ++ suffix) w

open YutaUsage Yuta.GrantObservation Yuta.Term Yuta.Admission Yuta.Metatheory

theorem weight (b : Grant) : measure (history (encode b)) = b.weight := by
  have e : history (encode b) = sample b.weight := by
    rcases b.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [e,sampled]

private theorem covers (b : Grant) (v : Paths) (ok : Fits b (measure v)) :
    ∃ suffix, measure (v ++ suffix) = b.weight := by
  let extra := List.replicate (2 * (encode b).l.give) ((encode b).r.give == 1)
  refine ⟨extra,?_⟩
  rw [appendD]
  apply Grade.ext
  intro i
  have e := (Usage.small_iff _ _).mp (Usage.fits_iff.mp ok i)
  change (measure v).get i + (measure extra).get i = b.weight.get i
  generalize (measure v).get i = q at e ⊢
  dsimp only [extra]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    rcases b.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert e <;> cases q <;> decide

theorem maximum_iff {s : Stock} (h : Basic s) (w : Paths) :
    Maximum A s w ↔ ResourceSemantics.Same A w (history s) := by
  obtain ⟨b,rfl⟩ := (representable _).mp h
  simp only [Maximum,ResourceSemantics.kernelTest,ResourceSemantics.usage,weight]
  constructor
  · rintro ⟨ok,more⟩
    obtain ⟨z,hz⟩ := more (history (encode b)) (by
      rw [weight,Usage.fits_iff]; exact GrantObservation.self _)
    rw [appendD,weight] at hz
    exact Grade.ext fun i => rank_injective (Nat.le_antisymm (ok i).2
      (by rw [← hz]; exact Q.le_add _ _))
  · intro e
    rw [e,Usage.fits_iff]
    exact ⟨GrantObservation.self _,covers b⟩

/-- An arbitrary proposed multiplier has exactly the same billing
behavior iff it is a maximum. A single live argument detects the converse. -/
theorem billing_iff {s : Stock} (h : Basic s) (w : Paths) :
    (∀ x y, ResourceSemantics.Same A (plug w x ++ y) (bill s x y)) ↔ Maximum A s w := by
  rw [maximum_iff A h]
  simp only [ResourceSemantics.usage,bill,appendD,plugD]
  refine ⟨fun k => ?_,fun e x y => by rw [e]⟩
  simpa [show measure [true] = 1 from rfl,show measure [] = 0 from rfl,
    Rig.az,Rig.mc _ (1 : D),Rig.om] using k [true] []

theorem argument (b : Grant) (u v : Uses) :
    (fun i => measure (bill (encode b) (sample (u i)) (sample (v i)))) =
      Admission.Demand.logical.argument b u v := by
  funext i
  rw [bill,appendD,plugD,weight,sampled,sampled]
  rfl

/-- Reconstruct a kernel annotation; proofs of legality are erased. -/
def decode (s : Stock) (h : Basic s) : Grant where
  logical := (measure (history s)).get 0
  runtime := (measure (history s)).get 1
  marked := s.cert != 0
  ordered := (measure (history s)).ordered 0 1 (by decide)
  indexOnly := by
    obtain ⟨b,rfl⟩ := (representable s).mp h
    rw [weight,Grant.logical_eq]
    exact fun e => b.indexOnly (by simpa [encode] using e)

theorem decode_encode (b : Grant) : decode (encode b) (ContractBasis.sound b) = b := by
  have mark : ((encode b).cert != 0) = b.marked := by
    change (b.marked.toNat != 0) = b.marked
    cases b.marked <;> rfl
  unfold decode
  simp only [weight,Grant.logical_eq,Grant.runtime_eq,mark]

theorem encode_decode (s : Stock) (h : Basic s) : encode (decode s h) = s := by
  obtain ⟨b,rfl⟩ := (representable s).mp h
  rw [decode_encode]

/-- A nonreturned live token forces one logical use as well, even if
the logical token is returned (the mixed contract). -/
def mandatory (s : Stock) : Paths :=
  if s.r.give < s.r.need then [true] else if s.l.give < s.l.need then [false] else []

def residual (s : Stock) :=
  if s.l.need == s.l.give && s.r.need == s.r.give then s else ContractBasis.empty

theorem lower (b : Grant) : measure (mandatory (encode b)) = b.low := by
  have e : mandatory (encode b) = sample b.low := by
    rcases b.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [e,sampled]

theorem bounds_iff {s : Stock} (h : Basic s) (w : Paths) :
    ResourceSemantics.test A s w ↔
      ∀ i, rank ((measure (mandatory s)).get i) ≤ rank ((measure w).get i) ∧
        rank ((measure w).get i) ≤ rank ((measure (history s)).get i) := by
  obtain ⟨b,rfl⟩ := (representable _).mp h
  rw [ResourceSemantics.kernelTest,lower,weight]; rfl

/-- The lower endpoint is itself attainable and least, including mixed. -/
theorem least_iff {s : Stock} (h : Basic s) (w : Paths) :
    (ResourceSemantics.test A s w ∧
      ∀ v, ResourceSemantics.test A s v →
        ∀ i, rank ((measure w).get i) ≤ rank ((measure v).get i)) ↔
      ResourceSemantics.Same A w (mandatory s) := by
  have lo : ResourceSemantics.test A s (mandatory s) := by
    rw [bounds_iff A h]
    obtain ⟨b,rfl⟩ := (representable _).mp h
    rw [lower,weight]
    exact fun i => ⟨Nat.le_refl _,YutaUsage.bounds b i⟩
  rw [ResourceSemantics.usage]
  constructor
  · rintro ⟨ok,p⟩
    exact Grade.ext fun i => rank_injective (Nat.le_antisymm (p _ lo i)
      (((bounds_iff A h _).mp ok i).1))
  · intro e
    rw [bounds_iff A h,e]
    exact ⟨(bounds_iff A h _).mp lo,fun v hv i => ((bounds_iff A h v).mp hv i).1⟩

theorem keep_rule (b : Grant) : residual (encode b) = encode (keep b) := by
  rcases b.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem input_rule (live : Bool) (b : Grant) :
    (live && (encode b).l.need != 0) = Admission.Demand.input live b := by
  rcases b.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem copy_rules (d : Yuta.Typing.Sig) (g : Ctx) (b : Grant) (t x : Expr) :
    (Asks d g ⟨b,t⟩ ↔ ((encode b).l.give ≠ 0 → Copyable d (marks g) t)) ∧
    (Gives d g b x ↔ ((encode b).cert ≠ 0 → Copyable d (marks g) x)) := by
  have a : (b.logical == .many) = true ↔ (encode b).l.give ≠ 0 := by
    change _ ↔ (flow b.logical).give ≠ 0
    cases b.logical <;> decide
  have c : b = .copied ↔ (encode b).cert ≠ 0 := by
    rw [← Grant.marked_iff]
    change _ ↔ b.marked.toNat ≠ 0
    cases b.marked <;> decide
  simp only [Asks,Gives,a,c,and_self]

/-- Compute the vocabulary from the independent spatial enumeration. -/
def grants : List Grant :=
  basis.attach.map fun s => decode s.val ((enumerated _).mp s.property)

theorem complete (b : Grant) : b ∈ grants := by
  exact List.mem_map.mpr ⟨⟨encode b,(enumerated _).mpr (ContractBasis.sound b)⟩,
    List.mem_attach ..,decode_encode b⟩

theorem seven : grants.Nodup ∧ grants.length = 7 := by decide

#print axioms spans_iff
#print axioms minimum
#print axioms six
#print axioms maximum_iff
#print axioms billing_iff
#print axioms argument
#print axioms decode_encode
#print axioms encode_decode
#print axioms bounds_iff
#print axioms least_iff
#print axioms keep_rule
#print axioms input_rule
#print axioms copy_rules
#print axioms complete
#print axioms seven

end Yuta.GrantBasis
