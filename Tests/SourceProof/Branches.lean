import Tests.SourceProof.Meaning

/-! Branches as ordered partial observations. These laws concern the written
semantics. Typing, single-use obligations and termination remain separate. -/
namespace Surface.Meaning
abbrev Arms := List (Pat × Syn)
abbrev Bindings := List (String × Val)

theorem let_match (all : List Module) (n : Nat) (home : String) (vars : Bindings)
    (p u q ty x b) :
    evalAt all n home vars (.bind p u q ty x b) =
    evalAt all n home vars (.cases p x "" [(q,b)]) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [evalAt.eq_def,evalAt.eq_def all (n+1) home vars (.cases ..)]
    cases h : evalAt all n home vars x <;> simp [choose,h]
    rename_i v
    cases fits q v <;> rfl

theorem choose_append (as bs : Arms) (v : Val) :
    choose (as ++ bs) v = (choose as v <|> choose bs v) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨q,b⟩ := a
    simp only [choose,List.cons_append,List.findSome?_cons] at *
    cases fits q v <;> first | rfl | exact ih

/-- A remaining case has a value in the domain, but no matching pattern. -/
def uncovered (domain : Val → Prop) (as : Arms) (v : Val) :=
  domain v ∧ choose as v = none

theorem uncovered_iff (domain : Val → Prop) (as : Arms) (v : Val) :
    uncovered domain as v ↔ domain v ∧ ∀ a ∈ as, fits a.1 v = none := by
  unfold uncovered
  apply and_congr_right
  intro _
  induction as with
  | nil => simp [choose]
  | cons a as ih =>
    obtain ⟨q,b⟩ := a
    simp only [choose,List.findSome?_cons] at *
    cases e : fits q v <;> simp [e,ih]

theorem residual_cases (domain : Val → Prop) (as bs : Arms) :
    uncovered domain (as ++ bs) = uncovered (uncovered domain as) bs := by
  funext v
  simp only [uncovered,choose_append]
  cases choose as v <;> simp

theorem exhaustive_iff (domain : Val → Prop) (as : Arms) :
    (∀ v, domain v → ∃ branch, choose as v = some branch) ↔
      ∀ v, ¬ uncovered domain as v := by
  apply forall_congr'
  intro v
  unfold uncovered
  cases choose as v <;> simp

/-- A first matching branch cannot be reordered past another matching one. -/
theorem order_matters (p : Pos) :
    let a : Pat × Syn := (.wild p,.name p "A" [])
    let b : Pat × Syn := (.wild p,.name p "B" [])
    choose [a,b] .proof ≠ choose [b,a] .proof := by
  intro a b e
  have bad : ("A" : String) = "B" := by
    change some (([] : Bindings),Syn.name p "A" []) = some ([],Syn.name p "B" []) at e
    have q := congrArg Prod.snd (Option.some.inj e)
    injection q
  exact (by decide : ("A" : String) ≠ "B") bad

/-- Every recursive visit is at a smaller depth, whether direct, deep or
mutual. A simultaneous induction can reason about every such visit. -/
theorem run_induction (all : List Module)
    (P : String → Bindings → Syn → Val → Prop) (Q : Val → List Val → Val → Prop)
    (step : ∀ n, (∀ h g e v, evalAt all n h g e = some v → P h g e v) →
      (∀ f xs v, applyAt all n f xs = some v → Q f xs v) →
      (∀ h g e v, evalAt all (n+1) h g e = some v → P h g e v) ∧
      (∀ f xs v, applyAt all (n+1) f xs = some v → Q f xs v))
    (empty : ∀ f, Q f [] f) (proof : ∀ xs, Q .proof xs .proof) :
    (∀ h g e v, Runs all h g e v → P h g e v) ∧
    (∀ f xs v, Comp.gives (applyAt all · f xs) v → Q f xs v) := by
  have aux : ∀ n, (∀ h g e v, evalAt all n h g e = some v → P h g e v) ∧
      (∀ f xs v, applyAt all n f xs = some v → Q f xs v) := by
    intro n
    induction n with
    | zero =>
      constructor
      · intro h g e v hh; simp [evalAt] at hh
      · intro f xs v hh
        cases xs with
        | nil => simp only [applyAt,Option.some.injEq] at hh; exact hh ▸ empty f
        | cons => cases f <;> simp only [applyAt,Option.some.injEq,reduceCtorEq] at hh; exact hh ▸ proof _
    | succ n ih => exact step n ih.1 ih.2
  exact ⟨fun h g e v ⟨n,p⟩ => (aux n).1 h g e v p,fun f xs v ⟨n,p⟩ => (aux n).2 f xs v p⟩

/-- The order of the resulting bindings is part of the semantics. -/
theorem tuple_elimination (p : Pos) (a b : Pat) (v w : Val) (env : Bindings) :
    fits (.tuple p a b) (.pair v w) = some env ↔
      ∃ left right, fits a v = some left ∧ fits b w = some right ∧ right ++ left = env := by
  cases x : fits a v <;> cases y : fits b w <;> simp [fits,x,y]

theorem constructor_elimination (p : Pos) (c d : String) (ps : List Pat) (vs : List Val)
    (env : Bindings) :
    fits (.ctor p c ps) (.con d vs) = some env ↔ c = d ∧ fits.go ps vs = some env := by
  by_cases h : c = d <;> simp [fits,h]

/-- A branch may be shadowed even when its own pattern has a witness. -/
theorem unreachable_inhabited (p : Pos) (a b : Syn) (v : Val) :
    fits (.wild p) v = some [] ∧
    choose [(.wild p,a),(.wild p,b)] v = some ([],a) := ⟨rfl,rfl⟩

end Surface.Meaning
