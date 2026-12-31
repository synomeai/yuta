import research.ResourceOrigin.Paths
import Yuta.Kernel.Terms
import Yuta.Kernel.Budget

namespace Yuta.Origin
open YutaUsage Yuta.Term Yuta.Metatheory Shape

/-- Five observations forget whether a repeated use was live once or many times.
The exact mixed contract additionally observes the runtime count. -/
def policy (b : Grant) : Port :=
  match b.logical with
  | .none => .absent
  | .once => .exact b.live
  | .many => .free b.live

def ceiling : Port → Shape
  | .absent => empty
  | .exact b => shape [b]
  | .free b => shape [b,b]

def active (b : Grant) := policy b != .absent

def forget (d : D) : Shape :=
  match d.get 0,d.get 1 with
  | .none,_ => empty
  | .once,.none => hidden
  | .once,_ => visible
  | .many,.none => hiddenMany
  | .many,_ => other

abbrev e : D := pair 1 0 (by decide)
abbrev g : D := pair .many 0 (by decide)
abbrev mixed : D := pair .many 1 (by decide)
abbrev top : D := pair .many .many (by decide)

namespace Reference
/-- Give an arbitrary two-channel demand its own unmarked contract. -/
def plain (u : D) : Grant := ⟨u.get 0,u.get 1,false,u.ordered 0 1 (by decide), by simp⟩

theorem plain_weight (u : D) : (plain u).weight = u := by
  apply Grade.ext
  intro i
  match i with
  | 0 => exact Grant.logical_eq _
  | 1 => exact Grant.runtime_eq _

/-- The production representation covers every ordered weight,
with the copy mark available precisely at weight zero. -/
theorem represented (w : D) (mark : Bool) :
    (∃ m : Grant, m.weight = w ∧ m.marked = mark) ↔ (mark = true → w = 0) := by
  constructor
  · rintro ⟨m,rfl,rfl⟩ h
    rw [m.marked_iff.mp h]; rfl
  · cases mark with
    | false => exact fun _ => ⟨plain w,plain_weight w,rfl⟩
    | true => exact fun h => ⟨.copied,(h rfl).symm,rfl⟩

theorem injective {m n : Grant} : m.weight = n.weight ∧ m.marked = n.marked ↔ m = n := by
  refine ⟨fun ⟨w,k⟩ => ?_,by rintro rfl; exact ⟨rfl,rfl⟩⟩
  have a := m.logical_eq.symm.trans ((congrArg (·.get 0) w).trans n.logical_eq)
  have b := m.runtime_eq.symm.trans ((congrArg (·.get 1) w).trans n.runtime_eq)
  cases m; cases n; congr

/-- The latent mark separates the two grants with zero weight. -/
theorem weight_mark {m n : Grant} :
    m = n ↔ m.weight = n.weight ∧ (m = .copied ↔ n = .copied) := by
  rw [← injective, Bool.eq_iff_iff (a := m.marked), Grant.marked_iff, Grant.marked_iff]

end Reference

theorem casesD (d : D) : d = 0 ∨ d = e ∨ d = 1 ∨ d = g ∨ d = mixed ∨ d = top := by
  have ext (x y : D) : x = y ↔ ∀ i, x.get i = y.get i :=
    ⟨by rintro rfl i; rfl, Grade.ext⟩
  simp only [ext,Fin.forall_fin_two]
  simpa only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] using! six d

theorem merge (a b : D) : forget (a+b) = add (forget a) (forget b) := by
  rcases casesD a with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases casesD b with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem scale (a b : D) : forget (a*b) = mul (forget a) (forget b) := by
  rcases casesD a with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases casesD b with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem coeff (b : Grant) : forget b.weight = ceiling (policy b) ∧ b.consumes = active b := by
  rcases b.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

local instance (p : Port) (s : Shape) : Decidable (permits p s) := by
  rcases p with _|(_|_)|(_|_) <;> unfold permits <;> infer_instance

theorem fit (b : Grant) (x : D) :
    Fits b x ↔ permits (policy b) (forget x) ∧ (b = .mixed → x.get 1 = 1) := by
  rcases casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases b.cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem precise (x y : D) :
    (∀ b, b ≠ .mixed → (Fits b x ↔ Fits b y)) ↔ forget x = forget y := by
  constructor
  · intro h
    have eq (b : Grant) (p : b ≠ .mixed) : permits (policy b) (forget x) ↔ permits (policy b) (forget y) := by
      simpa [fit,p] using h b p
    apply separates
    rintro (_|(_|_)|(_|_))
    · exact eq .index (by decide)
    · exact eq .erased (by decide)
    · exact eq .linear (by decide)
    · exact eq .ghostReuse (by decide)
    · exact eq .reuse (by decide)
  · intro h b ne; simp [fit,h,ne]

/-- Each contract accepts its own upper bound. -/
theorem fitsWeight (b : Grant) : Fits b b.weight := fun i => ⟨bounds b i,Nat.le_refl _⟩

/-- Mutual acceptance of upper bounds forces equal weights. -/
theorem mutualFits {b c : Grant} (bc : Fits b c.weight) (cb : Fits c b.weight) :
    b.weight = c.weight :=
  Grade.ext fun i => rank_injective (Nat.le_antisymm (cb i).2 (bc i).2)

/-- Test each bill against the contract whose upper bound is the other bill.
This argument is independent of the five-class projection. -/
theorem preciseAll (x y : D) : (∀ b, Fits b x ↔ Fits b y) ↔ x = y := by
  refine ⟨fun h => ?_, by rintro rfl b; rfl⟩
  rw [← Reference.plain_weight x, ← Reference.plain_weight y] at h ⊢
  exact mutualFits ((h _).mp (fitsWeight _)) ((h _).mpr (fitsWeight _))

/-- Exactly the families of grants without mixed admit a five-class test
that is correct on every bill. No restriction is placed on the test. -/
theorem five_iff (allowed : Grant → Prop) :
    (∃ check : Grant → Shape → Prop, ∀ b, allowed b → ∀ x, Fits b x ↔ check b (forget x)) ↔
      ¬ allowed .mixed := by
  constructor
  · rintro ⟨check,h⟩ yes
    have bad : Fits .mixed top := (h _ yes top).mpr ((h _ yes mixed).mp (by decide))
    exact (by decide : ¬ Fits .mixed top) bad
  · intro no
    refine ⟨fun b => permits (policy b),fun b hb x => ?_⟩
    have ne : b ≠ .mixed := by rintro rfl; exact no hb
    simp [fit,ne]

/-- Any encoding answering all seven contracts separates all six demands. -/
theorem faithful {A : Type} (encode : D → A) (check : Grant → A → Prop)
    (law : ∀ b x, Fits b x ↔ check b (encode x)) : Function.Injective encode := by
  intro x y eq
  exact (preciseAll x y).mp fun b => by rw [law,law,eq]

abbrev Row := Nat → Shape
def proj (u : Uses) : Row := fun i => forget (u i)
def canRepeat (b : Grant) : Prop := ∃ r, policy b = .free r
def captures (f : Ctx) (u : Row) := ∀ i b, f[i]? = some b → canRepeat b.mode ∨ u i = empty
def budget (f : Ctx) (u : Row) := ∀ i b, f[i]? = some b → permits (policy b.mode) (u i)
def reusable (f : Ctx) (u : Row) :=
  ∀ i b, f[i]? = some b → u i ≠ empty → canRepeat b.mode ∧ permits (.free (b.mode.runtime == .many)) (u i)

theorem noUse (x : D) : x.get 0 = 0 ↔ forget x = empty := by
  rcases casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
theorem repeatable (b : Grant) : b.weight.get 0 = .many ↔ canRepeat b := by
  rw [Grant.logical_eq]
  unfold canRepeat policy
  cases b.logical <;> simp

theorem cap (f : Ctx) (u : Uses) : Capture f u ↔ captures f (proj u) := by
  refine forall_congr' fun i => forall_congr' fun b => forall_congr' fun _ => ?_
  exact (Usage.absorb_iff ..).trans (or_congr (repeatable _) (noUse _))
theorem bound (f : Ctx) (u : Uses) : Yuta.Typing.Budget f u ↔ budget f (proj u) ∧
    ∀ i b, f[i]? = some b → b.mode = .mixed → (u i).get 1 = 1 := by
  simp only [Yuta.Typing.Budget,budget,proj,fit,forall_and]

theorem reuse (f : Ctx) (u : Uses) : Yuta.Typing.Reusable f u ↔ reusable f (proj u) := by
  have free (x : D) (r : Bool) :
      permits (.free r) (forget x) ↔ (x.get 1 ≠ 0 → r = true) := by
    rcases casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;> cases r <;> decide
  refine forall_congr' fun i => forall_congr' fun b => forall_congr' fun _ => ?_
  simp only [id_eq,Usage.absorb_channels,Fin.forall_fin_two,proj,← repeatable,Ne,
    ← noUse,free,Grant.runtime_eq,beq_iff_eq]
  exact ⟨fun h n => ⟨h.1 n,h.2⟩,fun h => ⟨fun n => (h n).1,
    fun n => (h fun z => n (by rw [Yuta.Typing.noPaid z]; rfl)).2 n⟩⟩
end Yuta.Origin
