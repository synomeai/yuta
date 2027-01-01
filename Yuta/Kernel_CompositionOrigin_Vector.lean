import Yuta.Kernel_CompositionOrigin_Context
import Yuta.Kernel_DependentClients

/-! The same program contexts with two choices of terminal experiment. -/
namespace CompositionOrigin.Vector
open Yuta.ResourceClients Yuta.ResourceClients.Erasure Yuta.ResourceClients.Dependent

def clients (again : Bool) : Language Unit (fun _ => Term) where
  Op _ _ := Test
  act c a := fill a c
  Test _ := Bool
  read b a := if again && b then passes (compile a) else passes a

abbrev EqAt (b : Bool) (a y : Term) := (clients b).Same (i := ()) a y

theorem flatten {b : Bool} {i j} (p : (clients b).Path i j) :
    ∃ c, ∀ a, (clients b).run p a = fill a c := by
  induction p with
  | done => exact ⟨.hole,fun _ => rfl⟩
  | cons o p ih =>
    obtain ⟨c,h⟩ := ih
    exact ⟨nest o c,fun a => (h (fill a o)).trans (nested a o c).symm⟩

theorem profile (b : Bool) (a y : Term) :
    EqAt b a y ↔ ∀ c : Test, (passes (fill a c) ↔ passes (fill y c)) ∧
      (b = true → (passes (compile (fill a c)) ↔ passes (compile (fill y c)))) := by
  rw [EqAt,Language.same_iff]
  constructor
  · intro h c
    let t : (clients b).Path () () := .cons c .done
    refine ⟨?_,?_⟩
    · simpa [t,Language.run,clients] using h t false
    · intro hb
      simpa [t,Language.run,clients,hb] using h t true
  · intro h j p test
    obtain ⟨c,d⟩ := flatten p
    rw [d,d]
    change Bool at test
    cases b <;> cases test <;> simp [clients] <;> first | exact (h c).1 | exact (h c).2 rfl

theorem source (a y : Term) : EqAt false a y ↔ cap 1 (cost a) = cap 1 (cost y) := by
  rw [profile,← pipelineExact]
  simp [pipelineIff]

theorem recheck (a y : Term) : EqAt true a y ↔ Same a y := by
  rw [profile,← operational]
  simp

/-- A replacement in both slots of substitution follows from admitting
both partial operations, independently of any cost multiplication law. -/
theorem substitute {b : Bool} {u u' t t' : Term}
    (hu : EqAt b u u') (ht : EqAt b t t') :
    EqAt b (replace u t) (replace u' t') := by
  have h {r r' s s' : Term} := (clients b).twoSlots (i := ()) (j := ()) (k := ()) (a := r) (a' := r') (b := s) (b' := s') replace
    (fun z => ⟨.cons (Test.outer z .hole) .done, fun _ => rfl⟩)
    (fun z => ⟨.cons (Test.inner z .hole) .done, fun _ => rfl⟩)
  exact ⟨h hu.1 ht.1,h hu.2 ht.2⟩

/-- Erasing code preserves vectors, yet replacing a term by its
compiled code in *source* clients needs exactly this extra condition. -/
theorem erase (b : Bool) (a : Term) :
    EqAt b a (compile a) ↔ cap 1 (cost a) = cap 1 (cost (compile a)) := by
  cases b
  · exact source _ _
  · simp [recheck,Same,both,use,twice]

/-- Unlimited residual-budget observations are strictly stronger. -/
theorem residual (a : Term) :
    (∀ n m, spend a n = some m ↔ spend (compile a) n = some m) ↔
      cost a = cost (compile a) := by
  simp only [balance]
  exact ⟨fun h => by have := (h (cost a) 0).mp rfl; omega,fun e => by simp [e]⟩

theorem gap :
    let t := Term.cat (.ghost .x) (.cat .x .x)
    EqAt true t (compile t) ∧ cost t ≠ cost (compile t) := by
  dsimp only
  rw [erase]
  decide
end CompositionOrigin.Vector
