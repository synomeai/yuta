import Yuta.Kernel_Information
namespace Z2
variable {W V C A : Type}

-- W includes candidate implementations, inputs, traces or deployment choices.
-- Checking is exact on all candidates. Execution only owes results on admitted ones.
def Checks (ok : W → Prop) (see : W → C) :=
  ∃ test : C → Prop, ∀ w, test (see w) ↔ ok w

def Executes (ok : W → Prop) (see : W → V) (allows : W → A → Prop) :=
  Yuta.Information.Uniform see fun w a => ok w → allows w a

theorem runIff (ok : W → Prop) (see : W → V) (allows : W → A → Prop) :
    Executes ok see allows ↔ ∀ v, ∃ a, ∀ w, ok w → see w = v → allows w a := by
  exact (Yuta.Information.uniform_iff see (fun w a => ok w → allows w a)).trans
    (forall_congr' fun _ => exists_congr fun _ => forall_congr' fun _ => forall_comm)

-- Exact, single-valued results have a coarsest observation on legal inputs.
theorem exactIff [Nonempty A] (ok : W → Prop) (see : W → V) (answer : W → A) :
    Executes ok see (fun w a => a = answer w) ↔
      ∀ x y, ok x → ok y → see x = see y → answer x = answer y := by
  have h := Yuta.Information.total_iff (fun w : Subtype ok => see w) (fun w => answer w)
  simp only [Yuta.Information.Factors, Yuta.Information.Uniform, Yuta.Information.Keeps,
    Subtype.forall] at h
  exact h.trans ⟨fun f x y p q => f x p y q, fun f x p y q => f x y p q⟩

-- An interface can be sufficient today and fail after one legal operation.
theorem afterStep (ok : W → Prop) (see : W → V) (step : W → W)
    (closed : ∀ w, ok w → ok (step w))
    (stable : ∀ x y, ok x → ok y → see x = see y → see (step x) = see (step y))
    {allows : W → A → Prop} (run : Executes ok see allows) :
    Executes ok see (fun w => allows (step w)) := by
  obtain ⟨f,k⟩ := run
  apply (runIff ..).mpr
  intro v
  by_cases hit : ∃ x, ok x ∧ see x = v
  · obtain ⟨x,hx,rfl⟩ := hit
    refine ⟨f (see (step x)),fun w hw eq => ?_⟩
    rw [stable x w hx hw eq.symm]
    exact k _ (closed _ hw)
  · exact ⟨f v,fun w hw eq => (hit ⟨w,hw,eq⟩).elim⟩

-- Three worlds, action i forbidden in world i. Any two have a common action.
def other (i a : Fin 3) := i ≠ a
def left (i : Fin 3) := decide (i = 0)
def right (i : Fin 3) := decide (i = 2)

theorem pairwise : ∀ i j : Fin 3, ∃ a, other i a ∧ other j a := by
  unfold other
  decide

theorem alternatives : Executes (fun _ => True) left other ∧ Executes (fun _ => True) right other := by
  refine ⟨⟨fun b => if b then 1 else 0,?_⟩,⟨fun b => if b then 0 else 2,?_⟩⟩ <;>
    unfold other <;> decide

-- Any observation coarser than both successful partitions is constant.
theorem noLeast (see : Fin 3 → V)
    (l : ∀ x y, left x = left y → see x = see y)
    (r : ∀ x y, right x = right y → see x = see y) :
    ¬ Executes (fun _ => True) see other := by
  rintro ⟨f,h⟩
  have e (i : Fin 3) : see i = see 1 := by
    by_cases k : i = 0
    · subst i; exact r 0 1 rfl
    · exact l i 1 (by simp [left,k])
  have bad := h (f (see 1)) trivial
  unfold other at bad
  rw [e (f (see 1))] at bad
  exact bad rfl
#print axioms Yuta.Information.factor
#print axioms exactIff
#print axioms noLeast
end Z2
