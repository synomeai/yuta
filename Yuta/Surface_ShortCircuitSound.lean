import Yuta.Surface_ShortCircuit
import Yuta.Kernel_Runs

namespace Surface.Machine.ShortCircuit
open Yuta.Term Yuta.Metatheory

variable {p : Prop}

theorem ignores_sound {f : Value} (h : ignores f = true) (n x) :
    enter (Machine.evalAt n) f x = enter (Machine.evalAt n) f .absent := by
  unfold ignores at h
  split at h <;> try contradiction
  all_goals cases n <;> simp [enter,Eval.beta,Machine.evalAt,evalWith,Code.layer,lookupSlot]

theorem fields_sim {call : Value → Value → E Value} {again again' : Value → E Value}
    (n : Nat) (h : ∀ f x, Sim p (enter (Machine.evalAt n) f x) (call f x))
    (k : ∀ x, Sim p (again x) (again' x)) (xs : List Value) (bits : List Bool) (f : Value) :
    Sim p (feed (enter (Machine.evalAt n)) again f (xs.zip bits)) (fields call again' f xs bits) := by
  refine Sim.fields h ?_ xs bits f
  intro u x
  by_cases skip : ignores u = true
  · simp only [skip,ite_true,pure_bind]
    intro v e
    obtain ⟨y,_,hy⟩ := bindOK.mp e
    rw [ignores_sound skip n y] at hy
    exact h u .absent v hy
  · simp only [skip]
    exact (k x).bind (h u)

theorem simulate (n m : Nat) : (∀ g c, Sim (n ≤ m) (Machine.evalAt n g c) (evalAt m g c)) ∧
    (∀ g rs arms v, Sim (n ≤ m) (Machine.dispatchAt n g rs arms v) (dispatchAt m g rs arms v)) :=
  simulateWith fields (@fields_sim) n m

end Surface.Machine.ShortCircuit
