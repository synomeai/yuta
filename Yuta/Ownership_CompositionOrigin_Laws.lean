import Yuta.Ownership_ResourceOrigin_CompositionBalance
import Yuta.Kernel_DependentClients
import Yuta.Kernel_ResourceOrigin_ContextObservation

/-! Exact pooling gap for any finite family of two-stage computations.
The second experiment measures occurrences in a pure vector fragment;
the last distinguishes kernel conversion from a resource observation. -/
namespace CompositionOrigin.Laws
open Yuta.ResourceBalance (Flow)
def total (f : Flow × Flow → Nat) : List (Flow × Flow) → Nat
  | [] => 0
  | a :: l => f a + total f l
def lack := total fun p => p.2.need - p.1.give
def excess := total fun p => p.1.give - p.2.need
def sum (f : Flow × Flow → Flow) : List (Flow × Flow) → Flow
  | [] => Flow.empty
  | a :: l => (f a).parallel (sum f l)
def pooled (l : List (Flow × Flow)) := (sum Prod.fst l).seq (sum Prod.snd l)
def separate := sum fun p => p.1.seq p.2

theorem totals (l : List (Flow × Flow)) :
    (separate l).need = (sum Prod.fst l).need + lack l ∧
    (separate l).give = (sum Prod.snd l).give + excess l ∧
    (sum Prod.fst l).give + lack l = (sum Prod.snd l).need + excess l := by
  unfold separate lack excess
  induction l with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons p l ih => simp only [sum,total,Flow.seq,Flow.parallel] at *; omega

/-- Pooling cancels exactly the smaller of total surplus and deficit. -/
theorem gap (l : List (Flow × Flow)) :
    (separate l).need = (pooled l).need + min (lack l) (excess l) ∧
    (separate l).give = (pooled l).give + min (lack l) (excess l) := by
  have := totals l
  simp only [pooled,Flow.seq]
  omega

theorem exchange (l : List (Flow × Flow)) :
    separate l = pooled l ↔ lack l = 0 ∨ excess l = 0 := by
  have := gap l
  cases a : separate l with
  | mk i j =>
    cases b : pooled l with
    | mk r s =>
      simp only [a,b,Flow.mk.injEq] at *
      omega

section Dep
open Yuta.ResourceClients.Dependent
theorem onceOnly (n m : Nat) : n * m = m ↔ m = 0 ∨ n = 1 := by
  by_cases e : m = 0
  · simp [e]
  · simpa [e] using (Nat.mul_left_inj (b := n) (c := 1) e)

/-- Only the input expression cost is compared, in each phase. -/
theorem inline (u t : Term) :
    (cost (replace u t) = cost u ∧ cost (compile (replace u t)) = cost (compile u)) ↔
    (cost u = 0 ∨ cost t = 1) ∧
    (cost (compile u) = 0 ∨ cost (compile t) = 1) := by
  rw [commute,substCost,substCost,onceOnly,onceOnly]

theorem allInputs (t : Term) :
    (∀ u, cost (replace u t) = cost u ∧
      cost (compile (replace u t)) = cost (compile u)) ↔
    cost t = 1 ∧ cost (compile t) = 1 := by
  simp only [inline]
  exact ⟨fun h => by simpa [cost,compile] using h .x,
    fun h _ => ⟨.inr h.1,.inr h.2⟩⟩
end Dep

open Yuta.Term Yuta.Metatheory Yuta.ContextObservation
def compatible (P : Expr → Prop) (x y : Expr) := Join x y ∧ eqv P x y

theorem coarsest (P : Expr → Prop) :
    stable P (compatible P) ∧
    ∀ R, stable P R → (∀ a b, R a b → Join a b) → ∀ a b, R a b → compatible P a b := by
  have t : stable P (eqv P) := (largest P Eq
    ⟨fun _ _ h => h ▸ Iff.rfl, fun D _ _ h => congrArg (fill D) h⟩).1
  exact ⟨⟨fun _ _ h => t.1 _ _ h.2,
    fun D _ _ h => ⟨underAll h.1 D,t.2 D _ _ h.2⟩⟩,
    fun R k j a b r => ⟨j a b r,(largest P R k).2 a b r⟩⟩

open Yuta.Closure.Separation
theorem strict : ∃ a b, Join a b ∧ ¬ compatible admit a b := by
  exact ⟨drop .index,drop .linear,(sameValue _).trans (sameValue _).symm,
    fun h => boundary.2.1 h.2⟩
theorem admittedCost :
    admit (drop .index) ∧ admit (drop .reuse) ∧
    Join (drop .index) (drop .reuse) ∧
    Yuta.Closure.Separation.cost .index ≠ Yuta.Closure.Separation.cost .reuse :=
  ⟨boundary.2.2.2.1,boundary.2.2.1,(sameValue _).trans (sameValue _).symm,boundary.2.2.2.2⟩

def borrow : Flow := ⟨1,1⟩
theorem conservativeGap :
  let l := [(borrow,Flow.empty),(Flow.empty,borrow)]
  pooled l = borrow ∧ separate l = ⟨2,2⟩ ∧
    (pooled l).rel 1 1 ∧ ¬ (separate l).rel 1 1 := by
  simp [borrow,pooled,separate,sum,Flow.empty,Flow.seq,Flow.parallel,Flow.rel]
theorem exactFrame (l : List (Flow × Flow)) (x y : Nat) :
    let δ := min (lack l) (excess l)
    (separate l).rel (x+δ) (y+δ) ↔ (pooled l).rel x y := by
  have := gap l
  dsimp only [Flow.rel]
  omega
end CompositionOrigin.Laws
