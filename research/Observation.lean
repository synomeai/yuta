import research.Strategy

/-! A pilot logical relation on closed observations. No fundamental lemma
    for arbitrary dependent K2 derivations is assumed here. -/
namespace Yuta.K2.Conv.Observation
open Strategy

inductive Shape where
  | ground
  | arrow (a b : Shape)
  | ghost (b : Shape)

def step : Policy → Code 0 → Option (Code 0)
  | .name => Code.step
  | .value => strictStep

inductive Eval (s : Policy) : Code 0 → Code 0 → Prop where
  | done : Eval s c c
  | more : step s c = some d → Eval s d z → Eval s c z

def dummy : Code 0 := .lam (.var 0)
def force : Policy → Code 0 → Code 0
  | .name, f => f
  | .value, f => .app f dummy

abbrev Ground := Term 0 → Code 0 → Prop

-- Tests an arrow by all related arguments. At a strict call boundary
-- arguments are already values. Ghost calls do not inspect the argument.
def Related (G : Ground) (s : Policy) : Shape → Term 0 → Code 0 → Prop
  | .ground, t, c => ∃ k u z, Heads t k u ∧ Eval s c z ∧ G u z
  | .arrow A B, t, c =>
    (s = .value → ∃ b, Eval s c (.lam b)) ∧
    ∀ x y, Related G s A x y → (s = .value → ∃ b, y = .lam b) →
      Related G s B (.app t x) (.app c y)
  | .ghost B, t, c =>
    (s = .value → ∃ b, Eval s c (.lam b)) ∧
    ∀ x, Related G s B (.app t x) (force s c)

variable {G : Ground} {s : Policy} {x : Term 0} {y : Code 0}

theorem groundExpand {u : Term 0} {z : Code 0}
    (a : Head x b u) (e : y = z ∨ step s y = some z)
    (r : Related G s .ground u z) : Related G s .ground x y := by
  rw [Related] at r ⊢
  obtain ⟨_,_,_,h,f,g⟩ := r
  refine ⟨_,_,_,.more a h,?_,g⟩
  rcases e with rfl|p
  · exact f
  · exact .more p f

theorem identity (G : Ground) (s : Policy) (A : Term 0) :
    Related G s (.arrow .ground .ground) (.lam k .linear A (.var 0)) dummy := by
  rw [Related]
  refine ⟨fun _ => ⟨_,.done⟩,?_⟩
  intro x y r val
  apply groundExpand Head.beta (.inr ?_) r
  cases s with
  | name => rfl
  | value =>
    obtain ⟨_,rfl⟩ := val rfl
    simp [step,dummy,strictStep,Code.replace]

-- The ghost body here is closed. The generated wrapper adds a fresh slot.
def suspend : Policy → Code 0 → Code 0
  | .name, c => c
  | .value, c => .lam (c.rename Fin.succ)

theorem cancel (c : Code n) (z : Code n) :
    (c.rename Fin.succ).replace (Fin.cases z Code.var) = c := by
  suffices ∀ {n m} (c : Code n) (a : Ren n m) (f : Fin m → Code n),
      (∀ i, f (a i) = .var i) → (c.rename a).replace f = c from
    this c _ _ (fun _ => rfl)
  intro n m t a f h
  induction t generalizing m with
  | var i => exact h i
  | app _ _ l r => simp [Code.rename,Code.replace,l a f h,r a f h]
  | lam _ ih =>
    simp only [Code.rename,Code.replace]
    apply congrArg Code.lam
    apply ih
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => simp [up,h,Code.rename]

theorem ghost (r : Related G s .ground x y) (A : Term 0) :
    Related G s (.ghost .ground) (.lam k .ghostReuse A (wk x)) (suspend s y) := by
  rw [Related]
  refine ⟨?_,?_⟩
  · rintro rfl; exact ⟨_,.done⟩
  intro arg
  apply groundExpand (z := y) Head.beta
  · cases s with
    | name => exact .inl rfl
    | value =>
      right
      simp [step,force,suspend,dummy,strictStep,cancel]
  · simpa only [inst_wk] using r

end Yuta.K2.Conv.Observation
