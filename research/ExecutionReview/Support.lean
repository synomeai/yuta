import YutaRun.Substitute
import YutaRun.Projection

namespace ExecutionReview.Support
open YutaRun YutaRun.Binding YutaRun.Meaning

-- Agreement only where a free slot can actually be mentioned.
def Agree (c : Code) (k : Nat) (g d : List Value) :=
  ∀ i, c.reads (k+i) = true → Same (read g i) (read d i)

theorem related (c : Code) (k : Nat) (g d : List Value) (ok : Agree c k g d) :
    T g d k c c := by
  induction c generalizing k with
  | absent => exact .absent
  | slot j =>
    by_cases h : j < k
    · exact .bound h
    · have e : k + (j-k) = j := by omega
      simpa only [e] using outer (k := k) (ok (j-k) (by simp [Code.reads,e]))
  | lam b t ih =>
    apply Template.lam
    apply ih
    intro i h
    apply ok
    simpa [Code.reads,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  | pair x y l r =>
    exact .pair (l k fun i h => ok i (by simp [Code.reads,h]))
      (r k fun i h => ok i (by simp [Code.reads,h]))
  | app x y l r =>
    exact .app (l k fun i h => ok i (by simp [Code.reads,h]))
      (r k fun i h => ok i (by simp [Code.reads,h]))
  | split x t l r =>
    apply Template.split (l k fun i h => ok i (by simp [Code.reads,h]))
    apply r
    intro i h
    apply ok
    rw [Code.reads,Bool.or_eq_true]
    exact .inr (by rwa [show k+i+2 = k+2+i by omega])

def mask (p : Nat → Bool) : List Value → List Value
  | [] => []
  | x::xs => (if p 0 then x else .absent) :: mask (p ∘ Nat.succ) xs

theorem readMask (g : List Value) (p : Nat → Bool) (i : Nat) :
    read (mask p g) i = if p i then read g i else .absent := by
  induction g generalizing i p with
  | nil => simp [mask,Meaning.read]
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (p ∘ Nat.succ) i

def trim (c : Code) (g : List Value) := mask (fun i => c.reads (1+i)) g

theorem closure (c : Code) (g : List Value) (live : Bool) :
    Same (.closure live c g) (.closure live c (trim c g)) := by
  apply Same.closure
  apply related
  intro i h
  simp only [trim,readMask,h,ite_true]
  exact .refl

-- Arbitrary clients, including ones returning a closure and later applying it.
theorem unobservable (c : Code) (g : List Value) (live : Bool)
    (client : Code) (env : List Value) (o : Origin) (b : UInt8) :
    (∃ k, eval k (.closure live c g :: env) client = .ok (.atom o b)) ↔
    (∃ k, eval k (.closure live c (trim c g) :: env) client = .ok (.atom o b)) :=
  (closure c g live).observe client env o b

-- Syntactic support overestimates semantic support even with a well-formed call.
def dead : Code := .lam false (.slot 1)
def drop : Code := .app (.lam true .absent) dead
theorem deadRead : drop.reads 0 = true ∧ ∀ g, eval 3 g drop = .ok .absent :=
  ⟨rfl,fun _ => rfl⟩
end ExecutionReview.Support
