import YutaRun.Direct
import research.InductiveTree

namespace InductiveReview
open YutaRun Direct Meaning
variable {d : Decl} {A B C : Type} {P : Value → Prop}

-- A concrete extension must tie local steps to the very same VM code.
-- The local proof may use results only for immediate children.
def Executes (op : Code) (x y : Value) :=
  Runs [x] (.app op (.slot 0)) y

structure Certificate (d : Decl) (P : Value → Prop) (C : Type) where
  spec : Algebra d (Payload P) C
  code : Code
  represents : C → Value → Prop
  step : ∀ (j : Tag d) (a : Data d j → Payload P) (k : Kid d j → Tree d (Payload P)),
    (∀ i, ∃ v, Executes code (fold (vm d P) (k i)) v ∧ represents (fold spec (k i)) v) →
    ∃ y, Executes code (fold (vm d P) (.roll j a k)) y ∧
      represents (spec j a (fun i => fold spec (k i))) y

theorem certified (c : Certificate d P C) (t : Tree d (Payload P)) :
    ∃ y, Executes c.code (fold (vm d P) t) y ∧ c.represents (fold c.spec t) y := by
  induction t with
  | roll j a k ih =>
    obtain ⟨y,run,ok⟩ := c.step j a k ih
    exact ⟨y,run,by rw [fold]; exact ok⟩

theorem atBoundary (c : Certificate d P C) {x : Value} (h : Built d P x) :
    ∃ t y, fold (vm d P) t = x ∧ c.represents (fold c.spec t) y ∧
      ∃ fuel, ∀ k ≥ fuel, eval k [x] (.app c.code (.slot 0)) = .ok y := by
  obtain ⟨t,rfl⟩ := decoded h
  obtain ⟨y,r,e⟩ := certified c t
  exact ⟨t,y,rfl,e,Meaning.Runs.eventually r⟩

-- The identity algebra rebuilds the abstract value. Its implementation
-- passes through the existing representation, with no traversal.
def identityCertificate (d : Decl) (P : Value → Prop) :
    Certificate d P (Tree d (Payload P)) where
  spec := Tree.roll
  code := .lam true (.slot 0)
  represents t v := fold (vm d P) t = v
  step := by
    intro j a k _
    have idFold : (id : Tree d (Payload P) → _) = fold Tree.roll :=
      unique Tree.roll id (fun _ _ _ => rfl)
    refine ⟨fold (vm d P) (.roll j a k),?_,?_⟩
    · exact .app .lam (.slot rfl rfl) rfl (.slot rfl rfl)
    · rw [← idFold]; rfl

end InductiveReview
