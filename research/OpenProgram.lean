import research.ToolchainContract
import research.OpenCorrectness
import YutaLink.Component

/- A semantic view of admitted drafts, not a serialization format.
   The receiver fixes B. The input of restore may be a dependent package.
   Failure means an illegal assembly, never a timeout. -/
namespace OpenProgramReview
open ToolchainContract
variable {O A D E : Type} {B : Goal O}

structure Draft (B : Goal O) where
  Input : Type
  restore : Input → Option B.Answer

namespace Draft
variable (w : Draft B)

def residual : w.Input → Prop := OpenCorrectness.accepts B.accepts w.restore

def refine (u : D → Option w.Input) : Draft B :=
  ⟨D, fun d => (u d).bind w.restore⟩

theorem resume (u : D → Option w.Input) (d : D) :
    (w.refine u).residual d ↔ OpenCorrectness.accepts w.residual u d :=
  OpenCorrectness.stages _ _ _ _

theorem squash (u : D → Option w.Input) (v : E → Option D) :
    (w.refine u).refine v = w.refine (fun e => (v e).bind u) := by
  simp [refine, Option.bind_assoc]

-- Restrict the answer type to actual assemblies. No dummy observation
-- or default inhabitant of a possibly empty answer type is required.
def view : Goal O where
  Answer := {p : w.Input × B.Answer // w.restore p.1 = some p.2}
  accepts p := B.accepts p.val.2
  observe p := B.observe p.val.2

def step : Step B w.view :=
  ⟨fun p => p.val.2, fun _ h => ⟨h,rfl⟩⟩

theorem realizes (o : O) :
    Possible w.view o ↔ ∃ a x, w.restore a = some x ∧ B.accepts x ∧ B.observe x = o := by
  constructor
  · rintro ⟨⟨⟨a,x⟩,h⟩,hx,ho⟩
    exact ⟨a,x,h,hx,ho⟩
  · rintro ⟨a,x,h,hx,ho⟩
    exact ⟨⟨(a,x),h⟩,hx,ho⟩

theorem cover :
    Keeps B w.view ↔ ∀ x, B.accepts x →
      ∃ a y, w.restore a = some y ∧ B.accepts y ∧ B.observe y = B.observe x := by
  constructor
  · exact fun h x hx => (w.realizes _).mp (h _ ⟨x,hx,rfl⟩)
  · rintro h _ ⟨x,hx,rfl⟩
    exact (w.realizes _).mpr (h x hx)
end Draft

-- Exact criterion for throwing away data under a chosen projection.
-- This is logical sufficiency, not an efficient algorithm for the quotient.
theorem recoverIff (key : A → D) (test : A → Prop) :
    (∃ t : D → Prop, ∀ x, test x ↔ t (key x)) ↔
    ∀ x y, key x = key y → (test x ↔ test y) := by
  constructor
  · rintro ⟨t,h⟩ x y e
    rw [h x,h y,e]
  · intro h
    refine ⟨fun d => ∃ x, key x = d ∧ test x, fun x => ⟨fun hx => ⟨x,rfl,hx⟩, ?_⟩⟩
    rintro ⟨y,e,hy⟩
    exact (h y x e).mp hy

-- Same current answers, different public outcomes after a pin.
def orientation (flip : Bool) : Draft both :=
  ⟨Bool, fun b => some (xor b flip)⟩

theorem sameRelation : ∀ (b : Bool),
    (orientation false).residual b ↔ (orientation true).residual b := by
  intro b
  simp [Draft.residual, OpenCorrectness.accepts, orientation, both]

theorem afterPin :
    Possible ((orientation false).refine (fun _ : Unit => some false)).view false ∧
    ¬ Possible ((orientation true).refine (fun _ : Unit => some false)).view false := by
  rw [Draft.realizes, Draft.realizes]
  simp [Draft.refine, orientation, both]

-- Integrate with actual kernel modules. This fragment requires all admissible
-- inputs within the interface budget. No external link identity is inferred.
namespace Checked
open YutaCore YutaUsage ModuleBoundary
variable {I J K T : Interface}
def answers (T : Interface) (ok : Component empty T → Prop)
    (obs : Component empty T → O) : Goal O := ⟨Component empty T, ok, obs⟩

def draft (ok : Component empty T → Prop) (obs : Component empty T → O)
    (f : Component I T) : Draft (answers T ok obs) :=
  ⟨Component empty I, fun a => some (chain a f)⟩

theorem replay (ok : Component empty T → Prop) (obs : Component empty T → O)
    (f : Component I T) (u : Component J I) :
    (draft ok obs f).refine (fun a : Component empty J => some (chain a u)) =
      draft ok obs (chain u f) := by
  simp [draft, Draft.refine, associative]

theorem entry (f : Component I T) (u : Component J I)
    {t A : Term T.n} {p : Plan T.n} (h : Accepted T.ctx t A p) :
    Accepted J.ctx (sub (chain u f).term t) (sub (chain u f).term A)
      (p.replace (chain u f).plan) :=
  (chain u f).fill h
end Checked
end OpenProgramReview

namespace OpenProgramReview
open ToolchainContract
variable {A O : Type} {B : Goal O}
def outcome (B : Goal O) (r : A → Option B.Answer) (a : A) (o : O) :=
  ∃ x, r a = some x ∧ B.accepts x ∧ B.observe x = o

-- Exact semantic key for future filtering by an arbitrary input predicate.
-- Singletons make the reverse implication possible.
theorem futureIff (r s : A → Option B.Answer) :
    (∀ (pin : A → Prop) (o : O), (∃ a, pin a ∧ outcome B r a o) ↔
                             (∃ a, pin a ∧ outcome B s a o)) ↔
    (∀ (a : A) (o : O), outcome B r a o ↔ outcome B s a o) := by
  constructor
  · intro h a o
    simpa using h (fun x => x = a) o
  · intro h pin o
    exact exists_congr (fun a => and_congr_right (fun _ => h a o))

-- Replacing the remaining input by a partial assembly only pulls the
-- graph back. The preserved observation need not name the provider.
theorem outcomeResume {D : Type} (r : A → Option B.Answer)
    (u : D → Option A) (d : D) (o : O) :
    outcome B (fun i => (u i).bind r) d o ↔
      ∃ a, u d = some a ∧ outcome B r a o := by
  cases h : u d <;> simp [h, outcome]

-- A forced fact need not have been authorized as an independent decision.
def answers (a b : Bool) (x y : Bool) : Prop :=
  (x = true → y = true) ∧ (a = true → x = true) ∧ (b = true → y = true)

theorem withdrawal :
    (∀ x y, answers true false x y ↔ answers true true x y) ∧
    (answers false false false false ∧ ¬ answers false true false false) := by
  unfold answers; decide
end OpenProgramReview
