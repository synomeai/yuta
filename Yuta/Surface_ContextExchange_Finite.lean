import Yuta.Surface_ContextExchange_Local

/-! A closed-world finite presentation. The work list contains facts
not yet generated. Deletion means a derivation was found. -/
namespace Yuta.ContextExchange.Finite
open Closure
variable {X : Type} [DecidableEq X]

structure Table (X : Type) where
  facts : List X
  full : ∀ x, x ∈ facts
  rules : List (List X × X)
  ok : X → Bool

variable (T : Table X)
def step (P : X → Prop) (x : X) :=
  ∃ args, (args,x) ∈ T.rules ∧ ∀ y ∈ args, P y

omit [DecidableEq X] in
theorem mono : Mono (step T) := by
  rintro P Q i x ⟨args,p,h⟩
  exact ⟨args,p,fun y m => i y (h y m)⟩

def fires (todo : List X) (x : X) :=
  T.rules.any fun r => decide (r.2 = x) && r.1.all fun y => decide (y ∉ todo)

theorem fires_iff (todo : List X) (x : X) :
    fires T todo x = true ↔ step T (fun y => y ∉ todo) x := by
  simp only [fires,List.any_eq_true,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨args,y⟩,m,e,h⟩
    change y = x at e
    subst y
    exact ⟨args,m,h⟩
  · rintro ⟨args,m,h⟩
    exact ⟨(args,x),m,rfl,h⟩

def prune (todo : List X) := todo.filter fun x => !(fires T todo x)
def saturate (todo : List X) : List X :=
  let t := prune T todo
  if _h : t.length < todo.length then saturate t else todo
termination_by todo.length
decreasing_by exact _h

theorem exactSat (todo : List X) (inv : ∀ x, x ∉ todo → Least (step T) x) :
    ∀ x, x ∉ saturate T todo ↔ Least (step T) x := by
  induction todo using saturate.induct T with
  | case1 todo t lt ih =>
    rw [saturate]; dsimp only; rw [dite_eq_left lt]
    apply ih
    intro x p
    by_cases q : x ∈ todo
    · have e : fires T todo x = true := by
        cases h : fires T todo x with
        | true => rfl
        | false => exact (p (List.mem_filter.mpr ⟨q,by simp [h]⟩)).elim
      exact close _ (mono T) (mono T inv _ ((fires_iff T todo x).mp e))
    · exact inv x q
  | case2 todo t ge =>
    rw [saturate]; dsimp only; rw [dite_eq_right ge]
    have sub : t.Sublist todo := List.filter_sublist
    have eq := sub.eq_of_length (Nat.le_antisymm sub.length_le (Nat.le_of_not_gt ge))
    intro x
    refine ⟨inv x,fun h => h (fun y => y ∉ todo) ?_⟩
    intro y s m
    have r : y ∈ t := eq.symm ▸ m
    have k : (!fires T todo y) = true := (List.mem_filter.mp r).2
    rw [(fires_iff T todo y).mpr s] at k
    contradiction

def check : Bool :=
  let rest := saturate T T.facts
  T.facts.all fun x => decide (x ∈ rest) || T.ok x

theorem correct :
    check T = true ↔ ∀ x, Least (step T) x → T.ok x = true := by
  have e := exactSat T T.facts (fun x h => (h (T.full x)).elim)
  simp only [check,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,T.full,true_implies]
  constructor
  · intro h x p
    exact (h x).resolve_left ((e x).mpr p)
  · intro h x
    by_cases m : x ∈ saturate T T.facts
    · exact .inl m
    · exact .inr (h x ((e x).mp m))

theorem compiled {S : Schema} {M N : Model S} {V : S.I → Type}
    (a : Env M V) (b : Env N V) [DecidableEq (Pairing M N)] (U : Table (Pairing M N))
    (rules : step U = Layer M N a b) (read : ∀ p, U.ok p = true ↔ Agree M N p) :
    check U = true ↔ Compatible M N a b := by
  simp only [correct,rules,read,leastTest]

end Yuta.ContextExchange.Finite
