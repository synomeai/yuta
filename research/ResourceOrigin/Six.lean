import research.ResourceOrigin.Projection
import research.ResourceOrigin.Structural

namespace Yuta.Origin
open YutaUsage Shape

def edge (b : Bool) : D := if b then 1 else e
def measure : Paths → D
  | [] => 0
  | b::w => edge b + measure w

theorem appendD (x y : Paths) : measure (x ++ y) = measure x + measure y := by
  induction x with
  | nil => exact (Rig.za _).symm
  | cons b x ih => rw [List.cons_append,measure,measure,ih,Rig.aa]

theorem plugD (x y : Paths) : measure (plug x y) = measure x * measure y := by
  have map (b : Bool) (w : Paths) : measure (w.map (fun c => b && c)) = edge b * measure w := by
    induction w with
    | nil => rw [List.map_nil,measure,Rig.mc,Rig.zm]
    | cons c w ih =>
      have step : edge (b && c) = edge b * edge c := by
        cases b <;> cases c <;> apply Grade.ext <;> intro i <;>
          rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
      rw [List.map_cons,measure,measure,step,ih,Rig.dist]
  induction x with
  | nil => exact (Rig.zm _).symm
  | cons b x ih =>
    change measure ((y.map fun c => b && c) ++ plug x y) = _
    rw [appendD,map,ih,measure,Rig.mc (edge b + measure x),Rig.dist,
      Rig.mc (measure y),Rig.mc (measure y)]

theorem projects (w : Paths) : forget (measure w) = shape w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have h : forget (edge b) = shape [b] := by cases b <;> rfl
    rw [measure,merge,h,ih,← append]; rfl

theorem fitsPaths (b : Grant) (w : Paths) :
    Fits b (measure w) ↔ Closure.Least Rule (policy b,w) ∧ (b = .mixed → (measure w).get 1 = 1) := by
  rw [fit,projects,permission,reflect]

/-- A canonical witness for an observed grade, not the original trace. -/
def sample (d : D) : Paths :=
  match d.get 0, d.get 1 with
  | .none, _ => []
  | .once, .none => [false]
  | .once, _ => [true]
  | .many, .none => [false,false]
  | .many, .once => [true,false]
  | .many, .many => [true,true]

theorem sampled (d : D) : Origin.measure (sample d) = d := by
  rcases casesD d with rfl|rfl|rfl|rfl|rfl|rfl <;>
    apply Grade.ext <;> intro i <;> rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl

theorem ontoD (d : D) : ∃ w, measure w = d := ⟨sample d, sampled d⟩

/-- Conversely, the traces accepted by a contract determine its weight.
The two canonical traces suffice, even when the copy marks differ. -/
theorem countOnly (b c : Grant) :
    (∀ w, Fits b (measure w) ↔ Fits c (measure w)) ↔ b.weight = c.weight := by
  constructor
  · intro h
    have test (x : D) : Fits b x ↔ Fits c x := by simpa only [sampled] using h (sample x)
    exact mutualFits ((test _).mpr (fitsWeight _)) ((test _).mp (fitsWeight _))
  · intro eq w
    simp only [Yuta.Metatheory.Usage.fits_iff,eq]

def oneLive (w : Paths) := w.count true = 1

def clip : Nat → Q
  | 0 => .none
  | 1 => .once
  | _ => .many

/-- Both coordinates count paths, saturating at two. -/
theorem measure_counts (w : Paths) :
    (measure w).get 0 = clip (w.count false + w.count true) ∧
    (measure w).get 1 = clip (w.count true) := by
  have next (k : Nat) : clip (k+1) = 1 + clip k := by
    match k with | 0 | 1 | _+2 => rfl
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons b w ih =>
    change (edge b).get 0 + (measure w).get 0 = _ ∧ (edge b).get 1 + (measure w).get 1 = _
    rw [ih.1,ih.2]
    cases b <;> simp [Nat.add_right_comm _ 1, ← Nat.add_assoc, next]
    · exact ⟨rfl,Rig.za _⟩
    · exact ⟨rfl,rfl⟩

theorem measure_zero (w : Paths) : measure w = 0 ↔ w = [] := by
  refine ⟨fun h => (reflect .absent w).mpr ?_, by rintro rfl; rfl⟩
  change shape w = .empty
  rw [← projects,h]; rfl

theorem clip_one (n : Nat) : clip n = 1 ↔ n = 1 := by
  match n with | 0 | 1 | _+2 => simp [clip] <;> decide

theorem live_iff (w : Paths) : oneLive w ↔ (measure w).get 1 = 1 := by
  rw [(measure_counts w).2,clip_one]; rfl

theorem refined (x y : Paths) :
    ((∀ c p, allows p (Context.put c x) ↔ allows p (Context.put c y)) ∧
      (oneLive x ↔ oneLive y)) ↔ measure x = measure y := by
  have h : (∀ c p, allows p (Context.put c x) ↔ allows p (Context.put c y)) ↔
      shape x = shape y := by simpa only [permission] using contextual x y
  rw [h,← projects,← projects,live_iff,live_iff]
  constructor
  · rintro ⟨r,s⟩
    exact (preciseAll _ _).mp fun b => by rw [fit,fit,r,s]
  · intro e; rw [e]; simp

end Yuta.Origin
