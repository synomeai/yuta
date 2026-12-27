import research.ResourceOrigin.Paths
import Yuta.Kernel.Spec.Terms

namespace Yuta.Origin
open YutaUsage UK2 UK3 Shape

def policy : Mode → Port
  | .index | .copied => .absent
  | .pass .linear => .exact true
  | .pass .erased => .exact false
  | .pass .reuse => .free true
  | .pass .ghostReuse => .free false

def ceiling : Port → Shape
  | .absent => empty
  | .exact b => shape [b]
  | .free b => shape [b,b]

def active (b : Mode) := policy b != .absent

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

theorem casesD (d : D) : d = 0 ∨ d = e ∨ d = 1 ∨ d = g ∨ d = mixed ∨ d = top := by
  rw [← pairEta d]
  suffices ∀ l r (h : rank r ≤ rank l), pair l r h = 0 ∨ pair l r h = e ∨
      pair l r h = 1 ∨ pair l r h = g ∨ pair l r h = mixed ∨ pair l r h = top from this _ _ _
  intro l r h
  cases l <;> cases r <;> simp [rank] at h
  · left; apply Grade.ext; intro i; simp [pair]; rfl
  · right; left; rfl
  · right; right; left; apply Grade.ext; intro i; simp [pair]; rfl
  · right; right; right; left; rfl
  · right; right; right; right; left; rfl
  · right; right; right; right; right; rfl

theorem merge (a b : D) : forget (a+b) = add (forget a) (forget b) := by
  rcases casesD a with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases casesD b with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem scale (a b : D) : forget (a*b) = mul (forget a) (forget b) := by
  rcases casesD a with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases casesD b with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem coeff (b : Mode) : forget b.weight = ceiling (policy b) ∧ b.consumes = active b := by
  cases b with
  | index | copied => exact ⟨rfl,rfl⟩
  | pass m => cases m <;> exact ⟨rfl,rfl⟩

theorem fit (b : Mode) (x : D) : Fits b x ↔ permits (policy b) (forget x) := by
  rcases casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;> cases b with
  | index | copied => simp [policy,permits,forget,e,g,mixed,top,pair] <;> decide
  | pass m => cases m <;> simp [policy,permits,forget,e,g,mixed,top,pair] <;> decide

theorem precise (x y : D) :
    (∀ b, Fits b x ↔ Fits b y) ↔ forget x = forget y := by
  simp only [fit]
  constructor
  · intro h
    apply separates
    rintro (_|(_|_)|(_|_))
    · exact h .index
    · exact h (.pass .erased)
    · exact h (.pass .linear)
    · exact h (.pass .ghostReuse)
    · exact h (.pass .reuse)
  · intro h b; rw [h]

abbrev Row := Nat → Shape
def proj (u : Uses) : Row := fun i => forget (u i)
def noneUsed : Row := fun _ => empty
def unitAt (i : Nat) : Row := fun j => if i == j then visible else empty
def outer (u : Row) : Row := fun i => u (i+1)
def sum (u v : Row) : Row := fun i => add (u i) (v i)
def through (b : Mode) (u : Row) : Row := fun i => mul (ceiling (policy b)) (u i)
def canRepeat (b : Mode) : Prop := ∃ r, policy b = .free r
def captures (f : Ctx) (u : Row) := ∀ i b, f[i]? = some b → canRepeat b.mode ∨ u i = empty
def budget (f : Ctx) (u : Row) := ∀ i b, f[i]? = some b → permits (policy b.mode) (u i)
def reusable (f : Ctx) (u : Row) :=
  ∀ i b, f[i]? = some b → u i ≠ empty → canRepeat b.mode ∧ permits (policy b.mode) (u i)

theorem noUse (x : D) : x.get 0 = 0 ↔ forget x = empty := by
  rcases casesD x with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
theorem repeatable (b : Mode) : b.weight.get 0 = .many ↔ canRepeat b := by
  cases b with
  | index | copied => simp [canRepeat,policy]; decide
  | pass m => cases m <;> simp [canRepeat,policy] <;> decide
theorem cap (f : Ctx) (u : Uses) : Capture f u ↔ captures f (proj u) := by
  simp only [Capture,captures,proj,repeatable,noUse]
theorem bound (f : Ctx) (u : Uses) : Param.Budget f u ↔ budget f (proj u) := by
  simp only [Param.Budget,budget,proj,fit]
theorem reuse (f : Ctx) (u : Uses) : Param.Reusable f u ↔ reusable f (proj u) := by
  simp only [Param.Reusable,reusable,proj,fit,repeatable,Ne,noUse]
theorem unit (i : Nat) : proj (delta i) = unitAt i := by
  funext j; simp only [proj,delta,unitAt]; split <;> rfl
theorem plusRow (u v : Uses) : proj (plus u v) = sum (proj u) (proj v) :=
  funext fun _ => merge _ _
theorem timesRow (b : Mode) (u : Uses) : proj (times b.weight u) = through b (proj u) := by
  funext i; simp only [proj,times,through,scale,(coeff b).1]
theorem tailRow (u : Uses) : proj (tail u) = outer (proj u) := rfl
end Yuta.Origin
