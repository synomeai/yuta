import research.ElimPrinciples
import research.RuntimeFamily

namespace IndexedRows
open YutaCore YutaUsage YutaRun Direct Direct.Elim InductiveReview Tests.Direct
open Binary (lin reuse)
variable {d : Decl} {A I : Type}

-- Synthesized indices: constructor equations are an algebra over the
-- original shape. No second recursion or measure on the index.
abbrev Fiber (alg : Algebra d A I) (i : I) := {t : Tree d A // fold alg t = i}

def eliminate (alg : Algebra d A I) (M : I → Tree d A → Sort u)
    (step : ∀ j a k, (∀ p, M (fold alg (k p)) (k p)) →
      M (alg j a (fun p => fold alg (k p))) (.roll j a k))
    (i : I) (t : Fiber alg i) : M i t.val := by
  obtain ⟨t,rfl⟩ := t
  exact elim (fun x => M (fold alg x) x) (fun j a k ih => by rw [fold]; exact step j a k ih) t

def lengthAlg (A : Type) : Algebra listD A Nat := fun j _ kids =>
  if h : j = consTag then
    kids (h.symm ▸ (⟨⟨1,by decide⟩,rfl⟩ : Kid listD consTag)) + 1
  else 0

theorem nilIndex (a : Data listD nilTag → A) (k : Kid listD nilTag → Tree listD A) :
    fold (lengthAlg A) (.roll nilTag a k) = 0 := rfl

def tailPos : Kid listD consTag := ⟨⟨1,by decide⟩,rfl⟩
theorem consIndex (a : Data listD consTag → A) (k : Kid listD consTag → Tree listD A) :
    fold (lengthAlg A) (.roll consTag a k) = fold (lengthAlg A) (k tailPos) + 1 := rfl

theorem impossible (a : Data listD consTag → A) (k : Kid listD consTag → Tree listD A) :
    fold (lengthAlg A) (.roll consTag a k) ≠ 0 := by rw [consIndex]; omega

-- A strictly smaller child can have the very same index.
theorem nondecreasing (a : Data listD consTag → A) (k : Kid listD consTag → Tree listD A) :
    Below listD A (k tailPos) (.roll consTag a k) ∧
    fold (fun _ _ _ => 0) (k tailPos) = fold (fun _ _ _ => 0) (.roll consTag a k) := by
  refine ⟨.edge tailPos,?_⟩
  cases k tailPos; rfl

-- Necessary condition for synthesis from the erased shape: uniqueness.
-- A phantom flag on an empty constructor has no such reconstruction.
theorem phantom : ¬ ∃ f : Unit → Bool, ∀ i : Bool, f () = i := by
  rintro ⟨f,h⟩
  have bad := (h true).symm.trans (h false)
  contradiction

-- Check an abstract Vec A family in the actual source calculus.
-- Outer slots: Nat (with constructors), A, V : Nat → Type, cons.
def vecTy : Term 4 := .pi .many .index (.var 3) (.univ 0)
def base : Ctx 5 := .bind (.bind (scope [natD]) .index (.univ 0)) .index vecTy
def succAt (o : Ops natD n) (x : Term n) := o.make s (.univ 0) [x]
def consTy : Term 5 :=
  .pi .many .index (.var 4) (.pi .many lin (.var 2)
    (.pi .once lin (.app (.var 2) (.var 1))
      (.app (.var 3) (succAt ns.up.up.up.up.up (.var 2)))))
def installedCtx := Ctx.bind base reuse consTy
def ctx : Ctx 9 := .bind (.bind (.bind installedCtx .index (.var 5)) lin (.var 3))
  lin (.app (.var 3) (.var 1))
def build (i : Term 9) : Term 9 := .app (.app (.app (.var 3) i) (.var 1)) (.var 0)
def next : Term 9 := succAt ns.up.up.up.up.up.up (.var 2)
def result (i : Term 9) : Term 9 := .app (.var 4) i
def plan : Plan 9 := .app lin (.app lin (.app .index (.var 3) .missing) (.var 1)) (.var 0)
example : YutaCheck.check 64 ctx (build (.var 2)) (result next) = .ok plan := rfl
example : YutaCheck.check 64 ctx (build (.var 2)) (result (.var 2)) =
    .error (.rejected .mismatch) := rfl
example : YutaCheck.check 64 ctx (build next) (result next) = .error (.rejected .mismatch) := rfl
example : plan.demand 2 = 0 ∧ plan.demand 1 = 1 ∧ plan.demand 0 = 1 ∧
    emit plan = some (.app (.app (.app (.slot 3) .absent) (.slot 1)) (.slot 0)) :=
  ⟨rfl,rfl,rfl,rfl⟩

end IndexedRows
