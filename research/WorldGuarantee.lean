import Init
namespace Z2
variable {W V C A : Type}

-- W includes candidate implementations, inputs, traces or deployment choices.
-- Checking is exact on all candidates. Execution only owes results on admitted ones.
def Checks (ok : W → Prop) (see : W → C) :=
  ∃ test : C → Prop, ∀ w, test (see w) ↔ ok w

def Executes (ok : W → Prop) (see : W → V) (allows : W → A → Prop) :=
  ∃ run : V → A, ∀ w, ok w → allows w (run (see w))

theorem checkIff (ok : W → Prop) (see : W → C) :
    Checks ok see ↔ ∀ x y, see x = see y → (ok x ↔ ok y) := by
  constructor
  · rintro ⟨_,h⟩ x y e
    rw [← h,← h y,e]
  · intro h
    refine ⟨fun c => ∃ w, see w = c ∧ ok w,fun w => ⟨?_,fun a => ⟨w,rfl,a⟩⟩⟩
    rintro ⟨x,e,a⟩
    exact (h x w e).mp a

theorem runIff (ok : W → Prop) (see : W → V) (allows : W → A → Prop) :
    Executes ok see allows ↔ ∀ v, ∃ a, ∀ w, ok w → see w = v → allows w a := by
  constructor
  · rintro ⟨f,h⟩ v
    exact ⟨f v,fun w p e => e ▸ h w p⟩
  · intro h
    obtain ⟨f,k⟩ := Classical.axiomOfChoice h
    exact ⟨f,fun w p => k _ w p rfl⟩

-- Exact, single-valued results have a coarsest observation on legal inputs.
theorem exactIff [Nonempty A] (ok : W → Prop) (see : W → V) (answer : W → A) :
    Executes ok see (fun w a => a = answer w) ↔
      ∀ x y, ok x → ok y → see x = see y → answer x = answer y := by
  constructor
  · rintro ⟨f,h⟩ x y hx hy e
    exact (h x hx).symm.trans ((congrArg f e).trans (h y hy))
  · intro h
    apply (runIff ..).mpr
    intro v
    by_cases reach : ∃ x, ok x ∧ see x = v
    · obtain ⟨x,p,e⟩ := reach
      exact ⟨answer x,fun w q d => h x w p q (e.trans d.symm)⟩
    · exact ⟨Classical.choice inferInstance,fun w p e => (reach ⟨w,p,e⟩).elim⟩

-- An interface can be sufficient today and fail after one legal operation.
theorem afterStep (ok : W → Prop) (see : W → V) (step : W → W)
    (closed : ∀ w, ok w → ok (step w))
    (stable : ∀ x y, ok x → ok y → see x = see y → see (step x) = see (step y))
    {allows : W → A → Prop} (run : Executes ok see allows) [Nonempty V] :
    Executes ok see (fun w => allows (step w)) := by
  obtain ⟨next,h⟩ := (exactIff ok see (see ∘ step)).mpr stable
  obtain ⟨f,k⟩ := run
  refine ⟨f ∘ next,fun w p => ?_⟩
  change allows (step w) (f (next (see w)))
  rw [h w p]
  exact k _ (closed _ p)

-- Three worlds, action i forbidden in world i. Any two have a common action.
def admit (_ : Fin 3) := True
def other (i a : Fin 3) := i ≠ a
def left (i : Fin 3) := decide (i = 0)
def right (i : Fin 3) := decide (i = 2)

theorem pairwise : ∀ i j : Fin 3, ∃ a, other i a ∧ other j a := by
  unfold other
  decide

theorem alternatives : Executes admit left other ∧ Executes admit right other := by
  refine ⟨⟨fun b => if b then 1 else 0,?_⟩,⟨fun b => if b then 0 else 2,?_⟩⟩ <;>
    unfold admit other <;> decide

-- Any observation coarser than both successful partitions is constant.
theorem noLeast (see : Fin 3 → V)
    (l : ∀ x y, left x = left y → see x = see y)
    (r : ∀ x y, right x = right y → see x = see y) :
    ¬ Executes admit see other := by
  rintro ⟨f,h⟩
  have e (i : Fin 3) : see i = see 1 := by
    by_cases k : i = 0
    · subst i; exact r 0 1 rfl
    · exact l i 1 (by simp [left,k])
  have bad := h (f (see 1)) trivial
  unfold other at bad
  rw [e (f (see 1))] at bad
  exact bad rfl
#print axioms checkIff
#print axioms exactIff
#print axioms noLeast
end Z2
