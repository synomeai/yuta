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

theorem fitsPaths (b : Mode) (w : Paths) :
    Fits b (measure w) ↔ Closure.Least Rule (policy b,w) := by
  rw [fit,projects,permission,reflect]

theorem ontoD (d : D) : ∃ w, measure w = d := by
  rcases casesD d with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[],rfl⟩
  · refine ⟨[false],?_⟩
    rw [measure,measure,Rig.ac,Rig.za]; rfl
  · refine ⟨[true],?_⟩
    rw [measure,measure,Rig.ac,Rig.za]; rfl
  · refine ⟨[false,false],?_⟩
    apply Grade.ext; intro i; rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
  · refine ⟨[true,false],?_⟩
    apply Grade.ext; intro i; rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl
  · refine ⟨[true,true],?_⟩
    apply Grade.ext; intro i; rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> rfl

def oneLive (w : Paths) := w.count true = 1

def clip : Nat → Q
  | 0 => .none
  | 1 => .once
  | _ => .many

private theorem classify (w : Paths) : (measure w).get 1 = clip (w.count true) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (edge b).get 1 + (measure w).get 1 = clip (List.count true (b::w))
    rw [ih,List.count_cons]
    generalize List.count true w = n
    cases b <;> cases n with
    | zero => rfl
    | succ n => cases n <;> rfl

theorem live_iff (w : Paths) : oneLive w ↔ (measure w).get 1 = 1 := by
  rw [classify]
  unfold oneLive
  generalize w.count true = n
  cases n with
  | zero => decide
  | succ n => cases n <;> simp [clip] <;> decide

theorem refined (x y : Paths) :
    ((∀ c p, allows p (Context.put c x) ↔ allows p (Context.put c y)) ∧
      (oneLive x ↔ oneLive y)) ↔ measure x = measure y := by
  have h : (∀ c p, allows p (Context.put c x) ↔ allows p (Context.put c y)) ↔
      shape x = shape y := by simpa only [permission] using contextual x y
  rw [h,← projects,← projects,live_iff,live_iff]
  generalize measure x = a
  generalize measure y = b
  constructor
  · rintro ⟨r,s⟩
    rcases casesD a with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases casesD b with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | rfl | cases r
    · have bad := s.mp rfl; cases bad
    · have bad := s.mpr rfl; cases bad
  · rintro rfl; exact ⟨rfl,Iff.rfl⟩

end Yuta.Origin
